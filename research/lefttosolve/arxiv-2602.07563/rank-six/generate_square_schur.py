"""Emit a kernel-checkable exact square degree-15 polynomial certificate
with actual Schur integer identities, not external axioms or native_decide."""
from pathlib import Path
import json,sys
from math import gcd
here=Path(__file__).parent
ps=json.loads((here/'RANK6_SHARP_COEFFICIENTS.json').read_bytes())['radius_polynomial_ascending']
D=len(ps)-1
v=[p*41**i*40**(D-i) for i,p in enumerate(ps)]
g=gcd(*v);p=[x//g for x in v]
polys=[p]
while len(p)>1:
 a,b=p[0],p[-1];assert abs(a)>abs(b)
 q=[a*x-b*y for x,y in zip(p,p[::-1])][:-1];c=gcd(*q);q=[v//c for v in q]
 assert (a*a-b*b)//c==q[0]
 polys.append(q);p=q
polys=polys[::-1]
def mon(x):return str(x) if x>=0 else '('+str(x)+')'
def form(c):
 return '+'.join(mon(a)+('' if i==0 else ('*w' if i==1 else '*w^'+str(i))) for i,a in enumerate(c))
out=['import SchurPair','','noncomputable section','namespace WastlundRankSixSquareSchur','open WastlundSchurPair','set_option maxRecDepth 16000','set_option maxHeartbeats 12000000','','def square (w : ℂ) : ℂ := '+form(ps),'']
for i,p in enumerate(polys):
 out+=['def p'+str(i)+' (w : ℂ) : ℂ := '+form(p),'def v'+str(i)+' (w : ℂ) : ℂ := '+form(p[::-1])]
 if i==0:
  out+=['theorem g0 (w : ℂ) (_ : ‖w‖ ≤ 1) : Good (p0 w) (v0 w) := initial (by norm_num [p0])',''];continue
 a,b=map(mon,(p[0],p[-1]));c=mon(polys[i-1][0]);h=i-1
 out += [f'theorem g{i} (w : ℂ) (hw : ‖w‖ ≤ 1) : Good (p{i} w) (v{i} w) := by',
 f'  have hs : |({b} : ℝ)| < |({a} : ℝ)| := by norm_num',
 f'  have z := lift hs (g{h} w hw) hw',
 f'  have f : ({c} : ℂ)*p{i} w = (({a} : ℝ) : ℂ)*p{h} w + (({b} : ℝ) : ℂ)*(w*v{h} w) := by',
 f'    unfold p{i} p{h} v{h}; push_cast; ring',
 f'  have r : ({c} : ℂ)*v{i} w = (({b} : ℝ) : ℂ)*p{h} w + (({a} : ℝ) : ℂ)*(w*v{h} w) := by',
 f'    unfold v{i} p{h} v{h}; push_cast; ring',
 '  rw [← f,← r] at z','  exact scale (by norm_num) z','']
out+=['/-- The exact normalized square rank-six numerator is nonzero on the closed 41/40 disk. -/',
'theorem closed_disk (u : ℂ) (hu : ‖u‖ ≤ (41/40:ℝ)) : square u ≠ 0 := by',
'  let w : ℂ := (40/41:ℂ)*u','  have hw : ‖w‖ ≤ 1 := by','    dsimp [w]','    rw [norm_mul]','    norm_num','    linarith',
f'  have h := (g{D} w hw).1',f'  have iden : ({g}:ℂ)*p{D} w = 40^{D}*square u := by',
f'    unfold w p{D} square; ring','  intro hz','  rw [hz,mul_zero] at iden',
f'  exact h ((mul_eq_zero.mp iden).resolve_left (by norm_num))',
'','end WastlundRankSixSquareSchur']
dest=Path(sys.argv[1]) if len(sys.argv)>1 else here/'RankSixSquareSchur.lean'
dest.write_text('\n'.join(out)+'\n');print(dest,dest.stat().st_size)
