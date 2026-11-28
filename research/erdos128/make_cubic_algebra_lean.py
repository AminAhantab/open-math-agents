"""Emit kernel-checkable Bernstein certificates; no numerical assumptions."""
import sys
from pathlib import Path
from math import comb
import sympy as s
sys.path.insert(0,str(Path(__file__).parent))
from cubic_potential_algebra import polys,bernstein,u,y

def lean(e):
 e=s.sympify(e)
 if e.is_Integer:return str(e)
 if e.is_Rational:return f'({e.p} / {e.q})'
 if e.is_Symbol:return str(e)
 if e.is_Add:return '('+' + '.join(lean(a) for a in e.args)+')'
 if e.is_Mul:return '('+' * '.join(lean(a) for a in e.args)+')'
 if e.is_Pow:return f'({lean(e.base)} ^ {int(e.exp)})'
 raise ValueError(e)

out=['import Mathlib.Tactic\n\nnamespace Erdos128CubicAlgebra\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 4000\n']
for name,p in polys.items():
 lo,hi=(s.Rational(0),s.Rational(1,10)) if name.startswith('low') else (s.Rational(1,10),s.Rational(13,24))
 yl,yh=(s.Rational(0),s.Rational(1)) if name.startswith('low') else (s.Rational(0),s.Rational(1,10))
 expr=lean(p.as_expr());degu,degy=p.degree(u),p.degree(y)
 counter=[0]
 def rec(a,b,c,d,depth,hu0,hu1,hy0,hy1):
  cs=bernstein(p,a,b,c,d)
  if min(cs.values())>=0:
   i=counter[0];counter[0]+=1
   rhs_terms=[]
   for (j,k),z in cs.items():
    if z:
     z=z*comb(degu,j)*comb(degy,k)/(b-a)**degu/(d-c)**degy
     rhs_terms.append('('+' * '.join([lean(z)]+[f'({lean(base)} ^ {power})' for base,power in [(u-a,j),(b-u,degu-j),(y-c,k),(d-y,degy-k)] if power])+')')
   # Structural positivity expressions stay unexpanded.
   text=f'''private theorem {name}_cell_{i} (u y : ℚ)
    (hu0 : {lean(a)} ≤ u) (hu1 : u ≤ {lean(b)})
    (hy0 : {lean(c)} ≤ y) (hy1 : y ≤ {lean(d)}) :
    0 ≤ {expr} := by
  have h0 : 0 ≤ {lean(u-a)} := by linarith
  have h1 : 0 ≤ {lean(b-u)} := by linarith
  have h2 : 0 ≤ {lean(y-c)} := by linarith
  have h3 : 0 ≤ {lean(d-y)} := by linarith
  have heq : {expr} = {' + '.join(rhs_terms)} := by ring
  rw [heq]
  positivity
'''
   out.append(text)
   return '  '*depth+f'exact {name}_cell_{i} u y {hu0} {hu1} {hy0} {hy1}\n'
  assert depth<20
  if p.degree(y)==0 or (depth-1)%2==0:
   mid=(a+b)/2;vn=f'hU{depth}'
   aa=rec(a,mid,c,d,depth+1,hu0,vn,hy0,hy1)
   bb=rec(mid,b,c,d,depth+1,f'(le_of_not_ge {vn})',hu1,hy0,hy1)
   return '  '*depth+f'by_cases {vn} : u ≤ {lean(mid)}\n'+'  '*depth+'·\n'+aa+'  '*depth+'·\n'+bb
  mid=(c+d)/2;vn=f'hY{depth}'
  aa=rec(a,b,c,mid,depth+1,hu0,hu1,hy0,vn)
  bb=rec(a,b,mid,d,depth+1,hu0,hu1,f'(le_of_not_ge {vn})',hy1)
  return '  '*depth+f'by_cases {vn} : y ≤ {lean(mid)}\n'+'  '*depth+'·\n'+aa+'  '*depth+'·\n'+bb
 body=rec(lo,hi,yl,yh,1,'hu0','hu1','hy0','hy1')
 out.append(f'''theorem {name} (u y : ℚ)
    (hu0 : {lean(lo)} ≤ u) (hu1 : u ≤ {lean(hi)})
    (hy0 : {lean(yl)} ≤ y) (hy1 : y ≤ {lean(yh)}) :
    0 ≤ {expr} := by
'''+body)
 print(name,counter[0])
out.append('end Erdos128CubicAlgebra\n')
for name in polys:out.append('#print axioms Erdos128CubicAlgebra.'+name+'\n')
Path('research/erdos128/CubicPotentialAlgebra.lean').write_text('\n'.join(out))
