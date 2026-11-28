"""Exact polynomial diagnostics for a cubic/quadratic sparse-half potential.

Fractions are certified by expansion in a Bernstein basis on rational cells.
The output checks algebraic inequalities only, not the graph induction.
"""
from pathlib import Path
import json
import sympy as s
from math import comb

u,x,y=s.symbols('u x y')
Q1=lambda z:s.Rational(1,50)+s.Rational(2,25)*z+s.Rational(4,25)*z*z+z**3/4
Q2=lambda z:s.Rational(801,40000)+s.Rational(1683,20000)*z+s.Rational(31,250)*z*z
N=s.Rational(1,2)+u
D1=2*Q1(u)/N; D2=2*Q2(u)/N
l1=s.cancel((Q1(u)-s.Rational(1,50))/u-2*D1)
l2=s.diff(Q2(u),u)-2*(1+s.Rational(31,250))*D2

def poly(expr):
 z=s.cancel(expr)
 assert s.denom(z).is_number,z
 return s.Poly(s.expand(z),u,y)

polys={
 'low_cross':poly((-(Q1(u)-Q1(u-x)-x*x-l1*(x-D1))*N*N).subs(x,u*y)),
 'low_lambda':poly(-l1*N),
 'low_order':poly((s.Rational(11,24)+u+2*l1)*N),
 'low_tail':poly((D1-(Q1(u)-s.Rational(1,50))/u)*N),
 'high_cross':poly(-(Q2(u)-Q1(y)-(u-y)**2-l2*(u-y-D2))*N*N),
 'high_regular':poly(2*(1+s.Rational(31,250))*Q2(u)-N*s.diff(Q2(u),u)),
 'high_lambda':poly(-l2*N),
 'high_order':poly((s.Rational(11,24)+u+2*l2)*N),
 'high_tail':poly(-((s.cancel((Q2(u)-s.Rational(1,50))/u)-l2)**2+4*l2*D2)*u*u*N*N)
}

def bernstein(p,lo,hi,yl,yh):
 du,dy=p.degree(u),p.degree(y)
 q=s.Poly(p.as_expr().subs({u:lo+(hi-lo)*x,y:yl+(yh-yl)*y}),x,y)
 power=q.as_dict()
 coeff={}
 for i in range(du+1):
  for j in range(dy+1):
   coeff[i,j]=sum(c*s.Rational(comb(i,a),comb(du,a))*s.Rational(comb(j,b),comb(dy,b)) for (a,b),c in power.items() if a<=i and b<=j)
 return coeff

def certify(p,lo,hi,yl,yh,depth=0):
 cs=bernstein(p,lo,hi,yl,yh)
 if min(cs.values())>=0:return [(lo,hi,yl,yh,cs)]
 if depth>=18:raise RuntimeError(('not certified',lo,hi,yl,yh,min(cs.values())))
 # Split alternately, except y-independent polynomials.
 if p.degree(y)==0 or depth%2==0:
  mid=(lo+hi)/2
  return certify(p,lo,mid,yl,yh,depth+1)+certify(p,mid,hi,yl,yh,depth+1)
 mid=(yl+yh)/2
 return certify(p,lo,hi,yl,mid,depth+1)+certify(p,lo,hi,mid,yh,depth+1)

if __name__=='__main__':
 results={}
 for name,p in polys.items():
  lo,hi=(s.Rational(0),s.Rational(1,10)) if name.startswith('low') else (s.Rational(1,10),s.Rational(13,24))
  yl,yh=(s.Rational(0),s.Rational(1)) if name.startswith('low') else (s.Rational(0),s.Rational(1,10))
  cells=certify(p,lo,hi,yl,yh)
  print(name,'degrees',p.degree(u),p.degree(y),'cells',len(cells),'min',float(min(c for *_,cs in cells for c in cs.values())),flush=True)
  results[name]={'polynomial':str(p.as_expr()),'cells':[{'bounds':list(map(str,(a,b,c,d))),'coefficients':{f'{i},{j}':str(z) for (i,j),z in cs.items()}} for a,b,c,d,cs in cells]}
 Path('research/erdos128/cubic-potential-algebra.json').write_text(json.dumps(results,indent=2)+'\n')
 print('candidate root:',float(min(s.solve(s.Symbol('m')-Q2(s.Rational(1,2))+2*s.diff(Q2(u),u).subs(u,s.Rational(1,2))*s.Symbol('m')-4*(1+s.Rational(31,250))*s.Symbol('m')**2,s.Symbol('m')))))
