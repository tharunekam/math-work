"""Generate 49 exact disk certificates and the Lean coefficient table.

Everything is derived from the verified integer recurrence numerator, not fitted.
For v=4z/(r mn), r=43/40, put w=(2v-1)/(2-v). In homogeneous
coordinates z*[160(2+w)]=43mn(1+2w). The common positive normalization
is gcd times (mn)^4. A transformed coefficient polynomial in w is split as
q(1)+(1-w)*(beta+b1*w+...+b5*w^5). Each of 49 rows passes the l1 bound.
"""
from check_rank4_bridge import actual
from sympy.polys.rings import ring
from sympy import ZZ
from math import comb,gcd
from functools import reduce
from pathlib import Path
import json,hashlib
folder=Path(__file__).resolve().parent
P=actual()[0]
# Expand individually into the three offset/polynomial coordinates.
cells=[[ [0]*7 for j in range(7)]for i in range(7)]
for (i,j,k),v in P.items():
 a=i+k-4;b=j+k-4
 assert 0<=a<=6 and 0<=b<=6 and 0<=k<=6
 v=int(v)*43**k*160**(6-k)
 for t in range(7):
  h=sum(comb(k,f)*2**f*comb(6-k,t-f)*2**(6-k-t+f) for f in range(max(0,t-6+k),min(k,t)+1))
  for l in range(a+1):
   for s in range(b+1):
    cells[l][s][t]+=v*h*comb(a,l)*4**(a-l)*comb(b,s)*4**(b-s)
content=reduce(gcd,(v for row in cells for q in row for v in q))
tab=[];checks=[]
for i in range(7):
 row=[]
 for j in range(7):
  q=[c//content for c in cells[i][j]];assert all(x*content==y for x,y in zip(q,cells[i][j]))
  alpha=sum(q);bs=[-sum(q[t+1:]) for t in range(6)]
  assert alpha+bs[0]==q[0] and -bs[-1]==q[-1]
  assert all(bs[t]-bs[t-1]==q[t] for t in range(1,6))
  gap=alpha+2*bs[0]-2*sum(map(abs,bs[1:]))
  assert alpha>0 and gap>0
  row.append([alpha]+bs);checks.append([alpha,gap])
 tab.append(row)
def num(v):return str(v) if v>=0 else '('+str(v)+')'
def cases(param,vals,indent):
 return 'match '+param+'.val with\n'+''.join(' '*indent+'| '+str(i)+' => '+v+'\n' for i,v in enumerate(vals))+' '*indent+'| _ => 0'
# One seven-entry tuple per cell; lookup is definitional for closed Fin arguments.
defs=[]
for i,row in enumerate(tab):
 for j,vals in enumerate(row):
  defs.append(f'def t{i}{j} (k : Fin 7) : ℤ :=\n  '+cases('k',list(map(num,vals)),2))
for i in range(7):
 defs.append(f'def r{i} (j k : Fin 7) : ℤ :=\n  '+cases('j',[f't{i}{j} k' for j in range(7)],2))
defs.append('def data (i j k : Fin 7) : ℤ :=\n  '+cases('i',[f'r{i} j k' for i in range(7)],2))
defs.append('''abbrev Pairs := Fin 7 × Fin 7
def alphaZ (p : Pairs) : ℤ := data p.1 p.2 0
def betaZ (p : Pairs) : ℤ := data p.1 p.2 1
def tailZ (p : Pairs) (j : Fin 5) : ℤ := data p.1 p.2 ⟨j.val+2, by omega⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem table_checked : ∀ p : Pairs, 0 < alphaZ p ∧
    2 * (∑ j, |tailZ p j|) < alphaZ p + 2 * betaZ p := by decide

def component (p : Pairs) (w : ℂ) : ℂ :=
  WastlundRankFourSeparator.shape (alphaZ p : ℝ) (betaZ p : ℝ)
    (fun j => (tailZ p j : ℝ)) w

def combined (X Y w : ℂ) : ℂ :=
  ∑ p : Pairs, X^p.1.val * Y^p.2.val * component p w

theorem combined_ne_zero {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    combined (X : ℂ) (Y : ℂ) w ≠ 0 := by
  have ha (p : Pairs) : 0 < (alphaZ p : ℝ) := by exact_mod_cast (table_checked p).1
  have hg (p : Pairs) : (∑ j, |(tailZ p j : ℝ)|) < (alphaZ p : ℝ)/2+(betaZ p : ℝ) := by
    have h : (2 : ℝ)*(∑ j, |(tailZ p j : ℝ)|) < (alphaZ p : ℝ)+2*(betaZ p : ℝ) := by
      exact_mod_cast (table_checked p).2
    linarith
  have hpos : ∃ p : Pairs, 0 < X^p.1.val * Y^p.2.val := ⟨(0,0), by simp⟩
  simpa only [combined, component, Complex.ofReal_mul, Complex.ofReal_pow] using
    WastlundRankFourSeparator.weighted_ne_zero
      (fun p : Pairs => X^p.1.val * Y^p.2.val)
      (fun p => (alphaZ p : ℝ)) (fun p => (betaZ p : ℝ)) (fun p j => (tailZ p j : ℝ))
      (fun p => mul_nonneg (pow_nonneg hX _) (pow_nonneg hY _)) hpos ha hg w hw''')
src='import RankFourSeparator\n\nnoncomputable section\n\nopen scoped BigOperators\n\nnamespace WastlundRankFourTable\n\n'+'\n\n'.join(defs)+'\n\nend WastlundRankFourTable\n'
dest=folder.parent/'wastlund-owner/lean'
(dest/'RankFourTable.lean').write_text(src)
# GCD also enters the algebraic bridge. Archive the necessary tiny receipt.
r=dict(content=content,inputs='Normalized homogeneous substitution T=43mn(1+2w), U=160(2+w)',
       table_sha256=hashlib.sha256(json.dumps(tab,separators=(',',':')).encode()).hexdigest(),
       exact_decompositions=49,minimum_alpha=min(a for a,g in checks),
       minimum_integer_gap=min(g for a,g in checks),lean_candidate_sha256=hashlib.sha256(src.encode()).hexdigest())
(folder/'SEPARATOR_RECEIPT.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r))
