"""Adversarial tests for a proposed three-color sparse-half selection family.

B3: exact fractional half minimum in each union of two fixed color classes.
N3: all of N(v), completed from one color class, minimizing the linear cost.
No finite search proves the proposed universal selection statement.
"""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS','1')
os.environ.setdefault('OMP_NUM_THREADS','1')
import argparse,itertools,json,math,time
from pathlib import Path
from functools import lru_cache
import numpy as np
import networkx as nx
from scipy.optimize import linprog,minimize

@lru_cache(maxsize=32)
def bits(n):
 return ((np.arange(1<<n,dtype=np.uint64)[:,None]>>np.arange(n,dtype=np.uint64))&1).astype(np.float64)

def validate(A,col):
 assert np.array_equal(A,A.T) and not np.diag(A).any()
 assert set(np.unique(A)) <= {0,1}
 assert not np.trace(A@A@A)
 assert all(not A[i,j] or col[i]!=col[j] for i in range(len(A)) for j in range(i))

def subset_half(A,w,allowed,witness=False):
 """Exact enumeration of all vertices of the fractional-half box slice.
 Pairwise mass transfer makes some optimum have at most one partial atom.
 This routine uses floating point; exact rational checking is separate.
 """
 ids=np.asarray(allowed,dtype=int);W=w[ids];B=bits(len(ids));C=A[np.ix_(ids,ids)]
 mass=B@W; X=B*W; degrees=X@C;cost=np.einsum('ij,ij->i',X,degrees)/2
 rem=.5-mass
 vals=cost[:,None]+rem[:,None]*degrees
 ok=(B==0)&(rem[:,None]>=-1e-12)&(rem[:,None]<=W+1e-12)
 vals[~ok]=np.inf
 flat=int(np.argmin(vals));i,p=np.unravel_index(flat,vals.shape);best=float(vals[i,p])
 if not witness:return best
 out=np.zeros(len(w));out[ids]=X[i];out[ids[p]]=max(0,float(rem[i]))
 if np.isfinite(best):
  assert abs(out.sum()-.5)<1e-9 and np.all(out>=-1e-10) and np.all(out<=w+1e-9)
  assert abs(out@A@out/2-best)<1e-9
 return best,out,{'full':ids[np.flatnonzero(B[i])].tolist(),'partial':int(ids[p])}

def bipartite_half(A,w,left,right,witness=False):
 """Same box minimum, enumerating only one side and greedily filling the other.
 At an extreme optimum at most one coordinate is partial, so one of the two
 independent sides is full-or-empty. Check both choices for that side.
 """
 best=np.inf;answer=None;meta=None
 for L,R in [(left,right),(right,left)]:
  L=np.asarray(L,dtype=int);R=np.asarray(R,dtype=int)
  X=bits(len(L))*w[L];rem=.5-X.sum(axis=1)
  prices=X@A[np.ix_(L,R)];order=np.argsort(prices,axis=1,kind='stable')
  caps=w[R][order];sorted_prices=np.take_along_axis(prices,order,axis=1)
  before=np.cumsum(caps,axis=1)-caps
  take=np.clip(rem[:,None]-before,0,caps)
  costs=np.sum(take*sorted_prices,axis=1)
  costs[(rem < -1e-12)|(rem>w[R].sum()+1e-12)]=np.inf
  j=int(np.argmin(costs))
  if costs[j]<best:
   best=float(costs[j]);meta={'fixed_side':L.tolist(),'full':L[X[j]>0].tolist()}
   if witness:
    answer=np.zeros(len(w));answer[L]=X[j];answer[R[order[j]]]=take[j]
 if witness:
  if answer is not None:
   assert abs(answer.sum()-.5)<1e-9 and np.all(answer>=-1e-10) and np.all(answer<=w+1e-9)
   assert abs(answer@A@answer/2-best)<1e-9
  return best,answer,meta
 return best

class Family:
 def __init__(self,A,col,extensions='colors',alpha=.3999,pair_oracle='bipartite'):
  self.A=np.asarray(A,dtype=np.float64);self.col=np.asarray(col);self.n=len(col)
  validate(self.A,self.col)
  self.groups=[np.flatnonzero(self.col==k) for k in range(3)]
  self.pairs=[np.flatnonzero(self.col!=k) for k in range(3)]
  self.neigh=[np.flatnonzero(row) for row in self.A]
  comp=nx.from_numpy_array(1-self.A-np.eye(self.n))
  self.indep=list(nx.find_cliques(comp))
  self.I=np.zeros((len(self.indep),self.n))
  for i,S in enumerate(self.indep):self.I[i,S]=1
  self.extensions=extensions
  self.extension_sets=self.groups if extensions=='colors' else [np.asarray(S,dtype=int) for S in self.indep]
  self.alpha=alpha
  self.pair_oracle=pair_oracle
  self.extension_matrix=np.zeros((len(self.extension_sets),self.n))
  for k,C in enumerate(self.extension_sets):self.extension_matrix[k,C]=1

 def n3(self,w,witness=False):
  best=np.inf;answer=None;meta=None
  for v,N in enumerate(self.neigh):
   mass=w[N].sum()
   if mass>=.5-1e-12:
    out=np.zeros(self.n);r=.5
    for j in N:t=min(r,w[j]);out[j]=t;r-=t
    return (0.,out,{'vertex':v,'color':None}) if witness else 0.
   prices=self.A[:,N]@w[N]
   for k,C in enumerate(self.extension_sets):
    eligible=C[self.A[v,C]==0]
    if w[eligible].sum()+mass<.5-1e-12:continue
    order=eligible[np.argsort(prices[eligible],kind='stable')]
    r=.5-mass;cost=0.;out=np.zeros(self.n);out[N]=w[N]
    for j in order:
     t=min(r,w[j]);out[j]=t;cost+=t*prices[j];r-=t
     if r<=1e-13:break
    if cost<best:best=float(cost);answer=out;meta={'vertex':v,'extension_index':k,'extension_vertices':C.tolist()}
  return (best,answer,meta) if witness else best

 def n_fast(self,w,witness=False):
  best=np.inf;answer=None;meta=None
  for v,N in enumerate(self.neigh):
   mass=w[N].sum()
   if mass>=.5-1e-12:
    out=np.zeros(self.n);r=.5
    for j in N:t=min(r,w[j]);out[j]=t;r-=t
    return (0.,out,{'vertex':v,'extension_index':None}) if witness else 0.
   prices=self.A[:,N]@w[N];order=np.argsort(prices,kind='stable')
   caps=(self.extension_matrix*(1-self.A[v])*w)[:,order]
   rem=.5-mass;before=np.cumsum(caps,axis=1)-caps
   take=np.clip(rem-before,0,caps);costs=take@prices[order]
   costs[caps.sum(axis=1)<rem-1e-12]=np.inf
   k=int(np.argmin(costs))
   if costs[k]<best:
    best=float(costs[k]);meta={'vertex':v,'extension_index':k,'extension_vertices':self.extension_sets[k].tolist()}
    if witness:answer=np.zeros(self.n);answer[N]=w[N];answer[order]+=take[k]
  return (best,answer,meta) if witness else best

 def score(self,w,witness=False):
  if self.pair_oracle=='vertices':b=[subset_half(self.A,w,S,witness) for S in self.pairs]
  else:b=[bipartite_half(self.A,w,self.groups[(k+1)%3],self.groups[(k+2)%3],witness) for k in range(3)]
  ns=self.n3(w,witness) if self.pair_oracle=='vertices' else self.n_fast(w,witness)
  vals=[x[0] for x in b]+[ns[0]] if witness else b+[ns]
  j=int(np.argmin(vals))
  if not witness:return float(vals[j])
  val,out,meta=b[j] if j<3 else ns
  return val,out,dict(family='B3' if j<3 else ('N3' if self.extensions=='colors' else 'N_independent'),omitted_color=j if j<3 else None,detail=meta),vals

 def feasible_weight(self,rng):
  # Bounded weights prevent invisible vertices in the exploratory support.
  c=rng.normal(size=self.n)*.1
  r=linprog(c,A_ub=self.I,b_ub=np.full(len(self.I),self.alpha),A_eq=np.ones((1,self.n)),b_eq=[1],bounds=[(1e-4,.4)]*self.n,method='highs')
  return r.x if r.success else None

 def metrics(self,w):
  return {'density':float(w@self.A@w/2),'independence':float(max(self.I@w)),
          'min_degree':float(min(self.A@w)),'max_degree':float(max(self.A@w)),
          'color_masses':[float(sum(w[C])) for C in self.groups]}

 def optimize(self,w,maxiter=40,core=True):
  cons=[{'type':'eq','fun':lambda z:np.sum(z)-1,'jac':lambda z:np.ones(self.n)},
        {'type':'ineq','fun':lambda z:self.alpha-self.I@z,'jac':lambda z:-self.I}]
  if core:cons.append({'type':'ineq','fun':lambda z:z@self.A@z/2-.120001,'jac':lambda z:self.A@z})
  r=minimize(lambda z:-self.score(z),w,method='SLSQP',bounds=[(1e-5,.3999)]*self.n,
             constraints=cons,options={'maxiter':maxiter,'ftol':2e-11,'eps':2e-7})
  z=r.x
  ok=abs(z.sum()-1)<1e-7 and max(self.I@z)<=self.alpha+1e-7 and (not core or z@self.A@z/2>=.12-1e-7)
  return z if ok else w,{'success':bool(r.success),'message':str(r.message),'iterations':r.nit}

def random_host(n,rng):
 col=np.arange(n)%3;A=np.zeros((n,n),dtype=np.float64)
 edges=[(i,j) for i in range(n) for j in range(i) if col[i]!=col[j]]
 rng.shuffle(edges)
 for i,j in edges:
  if not np.any(A[i]*A[j]):A[i,j]=A[j,i]=1
 return A,col

def mutate_host(A,col,rng):
 A=A.copy();n=len(A)
 # Remove a local star, then saturate in a fresh random order.
 v=int(rng.integers(n));nbr=np.flatnonzero(A[v])
 for j in nbr:
  if rng.random()<.7:A[v,j]=A[j,v]=0
 edges=[(i,j) for i in range(n) for j in range(i) if col[i]!=col[j] and not A[i,j]]
 rng.shuffle(edges)
 for i,j in edges:
  if not np.any(A[i]*A[j]):A[i,j]=A[j,i]=1
 return A

def controls():
 cases=[]
 for name,G,col,expected in [
  ('C5',nx.cycle_graph(5),[0,1,0,1,2],.02),
  ('C6 fixed coloring',nx.cycle_graph(6),[0,1,2,0,1,2],0.),
  ('Petersen',nx.petersen_graph(),None,.02)]:
  if col is None:
   from ortools.sat.python import cp_model
   m=cp_model.CpModel();z=[m.new_int_var(0,2,f'c{i}') for i in G]
   for i,j in G.edges:m.add(z[i]!=z[j])
   sol=cp_model.CpSolver();st=sol.solve(m);assert st in (cp_model.OPTIMAL,cp_model.FEASIBLE)
   col=[sol.value(z[i]) for i in G]
  A=nx.to_numpy_array(G);F=Family(A,col);w=np.ones(len(G))/len(G)
  val,half,meta,vals=F.score(w,True);glob=subset_half(A,w,np.arange(len(G)))
  assert abs(val-expected)<1e-10 and abs(glob-expected)<1e-10,(name,val,glob)
  cases.append({'name':name,'family_minimum':val,'global_minimum':glob,'candidates':vals,'witness':half.tolist()})
 return cases

def main():
 p=argparse.ArgumentParser();p.add_argument('--seconds',type=float,default=180);p.add_argument('--n',type=int,default=18)
 p.add_argument('--seed',type=int,default=128);p.add_argument('--maxiter',type=int,default=45)
 p.add_argument('--output',default='research/erdos128/three-color-search.json');p.add_argument('--controls',action='store_true')
 p.add_argument('--extensions',choices=['colors','independent'],default='colors')
 p.add_argument('--alpha',type=float,default=.3999)
 p.add_argument('--pair-oracle',choices=['vertices','bipartite'],default='bipartite')
 args=p.parse_args()
 if args.controls:Path(args.output).write_text(json.dumps(controls(),indent=2)+'\n');print('controls passed');return
 rng=np.random.default_rng(args.seed);start=time.monotonic();best=None;attempts=0;feasible=0;history=[];elite=None
 while time.monotonic()-start<args.seconds:
  attempts+=1
  if elite is not None and rng.random()<.7:A,col=mutate_host(elite[0],elite[1],rng),elite[1]
  else:A,col=random_host(args.n,rng)
  F=Family(A,col,args.extensions,args.alpha,args.pair_oracle);w=F.feasible_weight(rng)
  if w is None:continue
  feasible+=1
  # Prefer a central feasible mixture instead of a sparse LP vertex.
  others=[F.feasible_weight(rng) for _ in range(3)]
  w=np.mean([w]+[x for x in others if x is not None],axis=0)
  z,opt=F.optimize(w,args.maxiter)
  score=F.score(z);metrics=F.metrics(z)
  row={'attempt':attempts,'feasible':feasible,'ratio':50*score,'seconds':time.monotonic()-start,**metrics,**opt}
  if best is None or score>best['value']:
   val,half,meta,vals=F.score(z,True)
   best={'n':args.n,'edges':[(i,j) for i in range(args.n) for j in range(i+1,args.n) if A[i,j]],
         'colors':col.tolist(),'weights':z.tolist(),'value':score,'ratio':50*score,'witness':half.tolist(),
         'winner':meta,'family_values':vals,'metrics':metrics}
   elite=A,col
   print(json.dumps({'new_best':row}),flush=True)
  history.append(row)
  result={'status':'sampling_only','seed':args.seed,'extensions':args.extensions,'alpha_cap':args.alpha,'pair_oracle':args.pair_oracle,'attempts':attempts,'feasible':feasible,'best':best,'history':history}
  if score>.0200001:
   result['status']='STRATEGY_FAILURE_REQUIRING_EXACT_CHECK';print(json.dumps(row),flush=True)
  Path(args.output).write_text(json.dumps(result,indent=2)+'\n')
  if score>.0200001:break
 print(json.dumps({'attempts':attempts,'feasible':feasible,'seconds':time.monotonic()-start,'best_ratio':best['ratio'] if best else None}),flush=True)

if __name__=='__main__':main()
