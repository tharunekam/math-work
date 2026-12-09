"""Build a polynomial witness for the transpose of the original square triangular system.
Polynomial coefficients are verified by Lean; no inversion at the evaluation point."""
from pathlib import Path
from subprocess import check_output
from math import prod,gcd
from sympy.polys.rings import ring
from sympy import ZZ
import sys
k=int(sys.argv[1]);p=Path(__file__).resolve().parent
R,u=ring('u',ZZ);nodes=[(0,0)]+[(i,j) for i in range(1,k+1) for j in range(i+1)]
diag={(0,0):R.one};edge={(0,0):{}}
for i,j in nodes[1:]:
 if j==i:
  diag[i,j]=R(i);edge[i,j]={(i,j-1):k*u,(i-1,j-1):R(i)}
 else:
  diag[i,j]=R((k-j)*i)-k*(i-j)*u;edge[i,j]={(i-1,j):R(i)}
  if j:edge[i,j][i,j-1]=k*(i-j+1)*(k-j)*u;edge[i,j][i-1,j-1]=R((k-j)*i)
D=prod(diag.values(),start=R.one);w={(k,k):D.exquo(diag[k,k])}
for ix in range(len(nodes)-2,-1,-1):
 v=nodes[ix]
 w[v]=sum((w[t]*edge[t][v] for t in nodes[ix+1:] if v in edge[t]),start=R.zero).exquo(diag[v])
common=gcd(*[int(a) for P in [D,*w.values()] for a in P.values()]);D=D.exquo(R(common));w={n:q.exquo(R(common)) for n,q in w.items()}
coeff=list(map(int,check_output([p/'finite_rank','--poly',str(k),str(k),str(k)]).split()))
P=sum((a*u**j for j,a in enumerate(coeff)),start=R.zero);scale=w[0,0].exquo(P);assert len(scale)==1 and scale[(0,)]>0
def ex(poly):
 if not poly:return '0'
 vals=[str(poly.get((i,),0)) for i in range(poly.degree()+1)]
 return 'WastlundIntegerSchur.value u ['+', '.join(vals)+']'
print('k',k,'monomial terms',sum(len(v) for v in w.values()),'text bytes',sum(len(ex(v)) for v in w.values()),'scale decimal digits',len(str(scale[(0,)])))
if len(sys.argv)<3:sys.exit(0)
def wr(name,lines):(p/(name+'.lean')).write_text('\n'.join(lines)+'\n')
ns=f'WastlundSquareClear{k}';base=f'SquareClear{k}Data'
def vals(poly):
 if not poly:return '[]'
 return '['+', '.join(str(poly.get((j,),0)) for j in range(poly.degree()+1))+']'
def iz(x):return '('+str(x)+')' if x<0 else str(x)
def pp(i,j):return f'p_{i}_{j}'
def ww(i,j):return f'w_{i}_{j}'
out=[f'import SquareSchurRank{k}','','noncomputable section',f'namespace {ns}','open WastlundIntegerSchur','set_option maxRecDepth 100000','']
for i,j in nodes:
 out += [f'def {pp(i,j)} : List ℤ := '+vals(w[i,j]),f'def {ww(i,j)} (u : ℂ) : ℂ := value u {pp(i,j)}']
out+=['def dp : List ℤ := '+vals(D),'def D (u : ℂ) : ℂ := value u dp','',f'end {ns}'];wr(base,out)
fm=f'SquareClear{k}Adjoint'
out=[f'import {base}','import SquareAdjointTools','noncomputable section',f'namespace {ns}','open WastlundIntegerSchur WastlundSquareAdjointTools','set_option maxRecDepth 100000','set_option maxHeartbeats 4000000','']
def aff(q):
 a,b=[int(q.get((i,),0)) for i in (0,1)];assert q==a+b*u
 return a,b
def affstr(a,b,sgn=1):return f'(({iz(sgn*a)}:ℂ)+({iz(sgn*b)}:ℂ)*u)'
for v in nodes:
 i,j=v;terms=[(diag[v],v,1)]+[(edge[t][v],t,-1) for t in nodes if v in edge[t]]
 pls=[f'(affine {iz(sign*aff(poly)[0])} {iz(sign*aff(poly)[1])} {pp(*idx)})' for poly,idx,sign in terms]
 target='D u' if v==(k,k) else '0'
 if v==(k,k):pls.append('(mulC (-1) dp)')
 expr=pls[0]
 for term in pls[1:]:expr='(plus '+expr+' '+term+')'
 eq=' + '.join(affstr(*aff(poly),sgn=sgn)+' * '+ww(*idx)+' u' for poly,idx,sgn in terms)+' = '+target
 out+= [f'theorem adj_{i}_{j} (u : ℂ) : {eq} := by',
       f'  have hc : zeroList {expr} = true := by decide +kernel',
       '  have h := zero_value u _ hc',
       '  simp only [value_plus, value_affine, value_mulC] at h',
       '  unfold '+' '.join([ww(*idx) for _,idx,_ in terms]+(['D'] if v==(k,k) else [])),
       '  push_cast at h','  linear_combination h','']
sc=int(scale[(0,)])
out += [f'theorem first (u : ℂ) : w_0_0 u = ({sc}:ℂ)*value u WastlundSquareSchurRank{k}.coefficients := by',
        f'  have h : p_0_0 = mulC {sc} WastlundSquareSchurRank{k}.coefficients := by decide +kernel',
        '  rw [w_0_0, h, value_mulC] <;> norm_num','',f'end {ns}'];wr(fm,out)
end=f'SquareClear{k}Result'
out=[f'import {fm}','noncomputable section',f'namespace {ns}','open WastlundIntegerSchur','set_option maxRecDepth 100000','set_option maxHeartbeats 20000000','',
 f'def off (z : ℂ) (L : ℕ → ℕ → ℂ) : Prop := ∀ i : ℕ, 1 ≤ i → i ≤ {k} → ∀ j : ℕ, j < i →',
 f'  ((({k}-j : ℕ):ℂ)*(({k}-{k}+i : ℕ):ℂ)-((i-j : ℕ):ℂ)*z)*L i j =',
 f'    (({k}-{k}+i : ℕ):ℂ)*L (i-1) j + if j=0 then 0 else',
 f'      ((i-j+1 : ℕ):ℂ)*(({k}-j : ℕ):ℂ)*z*L i (j-1)+(({k}-j : ℕ):ℂ)*(({k}-{k}+i : ℕ):ℂ)*L (i-1) (j-1)',
 f'def diagonal (z : ℂ) (L : ℕ → ℕ → ℂ) : Prop := ∀ i : ℕ, 1 ≤ i → i ≤ {k} →',
 f'  (({k}-{k}+i : ℕ):ℂ)*L i i=z*L i (i-1)+(({k}-{k}+i : ℕ):ℂ)*L (i-1) (i-1)','',
 f'theorem eliminate (u : ℂ) (L : ℕ → ℕ → ℂ) (h0 : L 0 0 = 1) (hO : off ({k}*u) L) (hD : diagonal ({k}*u) L) : D u * L {k} {k} = w_0_0 u := by']
for i,j in nodes[1:]:
 out.append(f'  have h_{i}_{j} := '+(f'hD {i} (by decide) (by decide)' if i==j else f'hO {i} (by decide) (by decide) {j} (by decide)'))
out+=['  norm_num at '+' '.join(f'h_{i}_{j}' for i,j in nodes[1:]),'  linear_combination',
 '    '+' +\n    '.join(f'w_{i}_{j} u * '+('h0' if i==0 else f'h_{i}_{j}') for i,j in nodes)+
 ' -\n    '+' -\n    '.join(f'L {i} {j} * (adj_{i}_{j} u)' for i,j in nodes),'',
 f'theorem r1 (z : ℂ) (hz : ‖z‖ ≤ {k}) (L : ℕ → ℕ → ℂ) (h0 : L 0 0 = 1) (hO : off z L) (hD : diagonal z L) : L {k} {k} ≠ 0 := by',
 f'  let u : ℂ := z/{k}',f'  have he : {k}*u = z := by unfold u; ring',f'  have hn : ‖u‖ ≤ 1 := by dsimp [u]; rw [norm_div]; norm_num <;> linarith',
 f'  have h := eliminate u L h0 (he.symm ▸ hO) (he.symm ▸ hD)','  intro hzero','  rw [hzero,mul_zero,first] at h',
 f'  exact (WastlundSquareSchurRank{k}.closed_disk u hn) ((mul_eq_zero.mp h.symm).resolve_left (by norm_num))','',f'end {ns}'];wr(end,out)
q=f'GhostSquarePhysical{k}'
wr(q,['import GhostHOneStepCandidate',f'import {end}','noncomputable section',f'namespace WastlundPhysicalSquare{k}',
 f'theorem nonzero (z : ℂ) (hz : ‖z‖ < {k}) : WastlundGhostPhysicalTriangle.registeredIntegralValue {k} {k} {k} z ≠ 0 := by',
 f'  obtain ⟨L,h0,ho,hd,hv⟩ := WastlundGhostH1Result.result {k} {k} {k} (by decide) (by decide) (by decide) z (by norm_num <;> exact hz)',
 f'  change WastlundGhostH1Assembly.momentGF {k} {k} {k} z ≠ 0','  rw [←hv]',f'  exact {ns}.r1 z hz.le L h0 ho hd',f'end WastlundPhysicalSquare{k}'])
