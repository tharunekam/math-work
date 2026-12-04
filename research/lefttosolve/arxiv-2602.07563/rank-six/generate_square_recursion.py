"""Exact adjugate row for the literal rank-six square recurrence.
The generated Lean proof independently verifies the complete integer
polynomial identity by one linear combination of its 27 defining equations.
"""
from pathlib import Path
import json,sys
from math import prod
from sympy.polys.rings import ring
from sympy import ZZ
R,U=ring('u',ZZ);k=6
ps=json.loads(Path(__file__).with_name('RANK6_SHARP_COEFFICIENTS.json').read_text())['radius_polynomial_ascending']
poly=sum(v*U**r for r,v in enumerate(ps));L=[(0,0)]+[(i,j) for i in range(1,k+1) for j in range(i+1)]
di={L[0]:R.one};edges={L[0]:{}}
for i,j in L[1:]:
 if j==i:
  di[i,j]=R(i);edges[i,j]={(i,j-1):6*U,(i-1,j-1):R(i)}
 else:
  di[i,j]=R((6-j)*i)-6*(i-j)*U;edges[i,j]={(i-1,j):R(i)}
  if j:edges[i,j][i,j-1]=6*(i-j+1)*(6-j)*U;edges[i,j][i-1,j-1]=R((6-j)*i)
D=prod(di.values(),start=R.one);w={(6,6):D.exquo(di[6,6])}
for ix in range(len(L)-2,-1,-1):
 v=L[ix]
 w[v]=sum((w[t]*edges[t][v] for t in L[ix+1:] if v in edges[t]),start=R.zero).exquo(di[v])
scale=w[0,0].exquo(poly);assert len(scale)==1 and scale[(0,)]>0
def expr(p):
 if not p:return '0'
 pieces=[]
 for (i,),c in sorted(p.items()):
  base=str(abs(c)) if not i else str(abs(c))+'*u'+('' if i==1 else '^'+str(i))
  pieces.append(((' - ' if c<0 else ' + ') if pieces else ('-' if c<0 else ''))+base)
 return ''.join(pieces)
o=['import RankSixSquareSchur','','noncomputable section','namespace WastlundRankSixSquareRecurrence','open WastlundRankSixSquareSchur','set_option maxHeartbeats 24000000','set_option maxRecDepth 16000','',
 'def pivots (u : ℂ) : ℂ := '+expr(D),'',
 'def off (z : ℂ) (L : ℕ → ℕ → ℂ) : Prop :=','  ∀ i : ℕ, 1 ≤ i → i ≤ 6 → ∀ j : ℕ, j < i →',
 '    (((6-j : ℕ):ℂ)*((6-6+i : ℕ):ℂ)-((i-j : ℕ):ℂ)*z)*L i j =',
 '      ((6-6+i : ℕ):ℂ)*L (i-1) j + if j=0 then 0 else',
 '        ((i-j+1 : ℕ):ℂ)*((6-j : ℕ):ℂ)*z*L i (j-1) + ((6-j : ℕ):ℂ)*((6-6+i : ℕ):ℂ)*L (i-1) (j-1)','',
 'def diag (z : ℂ) (L : ℕ → ℕ → ℂ) : Prop :=','  ∀ i : ℕ, 1 ≤ i → i ≤ 6 → ((6-6+i : ℕ):ℂ)*L i i =',
 '    z*L i (i-1)+((6-6+i : ℕ):ℂ)*L (i-1) (i-1)','',
 '/-- Entrywise algebra without any division by a spectral factor. -/',
 'theorem eliminate (u : ℂ) (L : ℕ → ℕ → ℂ) (h0 : L 0 0=1) (hO : off (6*u) L)',
 f'    (hD : diag (6*u) L) : pivots u * L 6 6 = ({scale[(0,)]}:ℂ)*square u := by']
for i,j in L[1:]:
 o.append(f'  have h{i}{j} := '+(f'hD {i} (by decide) (by decide)' if i==j else f'hO {i} (by decide) (by decide) {j} (by decide)'))
o+=['  norm_num at '+' '.join(f'h{i}{j}' for i,j in L[1:]),'  unfold pivots square','  linear_combination',
 '    '+' +\n    '.join('('+expr(w[i,j])+')*'+('h0' if i==0 else f'h{i}{j}') for i,j in L),'',
 '/-- The literal R1 square specialization, on an enlarged closed physical disk. -/',
 'theorem physical_nonzero (z : ℂ) (hz : ‖z‖ ≤ (123/20:ℝ)) (L : ℕ → ℕ → ℂ)',
 '    (h0 : L 0 0=1) (hO : off z L) (hD : diag z L) : L 6 6 ≠ 0 := by',
 '  let u : ℂ := z/6','  have eq : 6*u=z := by unfold u; ring','  have hb : ‖u‖ ≤ (41/40:ℝ) := by',
 '    dsimp [u]; rw [norm_div]; norm_num <;> linarith',
 '  have h := eliminate u L h0 (eq.symm ▸ hO) (eq.symm ▸ hD)','  intro hzero','  rw [hzero,mul_zero] at h',
 '  exact (closed_disk u hb) ((mul_eq_zero.mp h.symm).resolve_left (by norm_num))','',
 'end WastlundRankSixSquareRecurrence']
p=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('RankSixSquareRecurrence.lean')
p.write_text('\n'.join(o)+'\n');print(len(L)-1,'equations, positive numerator scale',scale,'Lean bytes',p.stat().st_size)
