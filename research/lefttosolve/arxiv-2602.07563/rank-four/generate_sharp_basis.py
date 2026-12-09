"""Compact independent polynomial certificate for the sharp rank-four radius.

Only 7³ small base integers and 7³ spectral-basis integers. Each of the 7^4
Bernstein entries is a single length-seven dot product; it is not an assumption.
The Lean inputs separate the (m,n) identity from the univariate disk transform.
"""
from pathlib import Path
from math import comb,gcd
from functools import reduce
from hashlib import sha256
import json,sys
from check_rank4_bridge import actual
folder=Path(__file__).resolve().parent
dest=folder.parent/'wastlund-owner/lean'
def rect(fn):return [[[fn(i,j,k) for k in range(7)]for j in range(7)]for i in range(7)]
def cases(param,vals):
 return 'match '+param+'.val with\n'+''.join('  | '+str(i)+' => '+v+'\n' for i,v in enumerate(vals))+'  | _ => 0'
def num(x):return str(x) if x>=0 else '('+str(x)+')'
def lean_defs(key,cells):
 defs=[f'def {key}{i}{j} (k : Fin 7) : ℤ :=\n  '+cases('k',list(map(num,cells[i][j]))) for i in range(7) for j in range(7)]
 defs.extend(f'def {key}r{i} (j k : Fin 7) : ℤ :=\n  '+cases('j',[f'{key}{i}{j} k' for j in range(7)]) for i in range(7))
 defs.append(f'def {key} (i j k : Fin 7) : ℤ :=\n  '+cases('i',[f'{key}r{i} j k' for i in range(7)]))
 return '\n\n'.join(defs)
def un(key):return ', '.join([key]+[f'{key}r{i}' for i in range(7)]+[f'{key}{i}{j}' for i in range(7) for j in range(7)])
def powers(a,b,c,d,k):
 return [sum(comb(k,i)*a**(k-i)*b**i*comb(6-k,j-i)*c**(6-k-j+i)*d**(j-i)
   for i in range(max(0,j-6+k),min(k,j)+1)) for j in range(7)]
P=actual()[0]; base=rect(lambda i,j,k:0)
for (i,j,k),v in P.items():
 a=i+k-4;b=j+k-4;assert 0<=a<=6 and 0<=b<=6
 for s in range(a+1):
  for q in range(b+1):
   base[s][q][k]+=int(v)*comb(a,s)*comb(b,q)*4**(a-s+b-q)
assert base==rect(lambda i,j,k:base[j][i][k])
kernel=rect(lambda k,s,j:0)
for k in range(7):
 ts=powers(430,431,1600,1600,k); ws=powers(1,2,2,1,k)
 for s in range(7):
  q=[v*ts[s] for v in ws]
  kernel[k][s]=[sum(q)]+[-sum(q[l+1:]) for l in range(6)]
dots=lambda i,j,s,l:sum(base[i][j][k]*kernel[k][s][l] for k in range(7))
mins=[None,None];digest=sha256()
for i in range(7):
 for j in range(7):
  for s in range(7):
   a,b,*c=[dots(i,j,s,l) for l in range(7)]
   gap=a+2*b-2*sum(map(abs,c))
   assert gap>0 and (a>0 or i==j==0)
   mins[0]=min(mins[0] or gap,gap)
   if i or j:mins[1]=min(mins[1] or a,a)
   digest.update((json.dumps([a,b]+c,separators=(',',':'))+'\n').encode())
assert mins==[84007693562220000000,194725201056425743788]
ns='WastlundRankFourSharp'
def wrap(imp,n,body):return imp+'\n\nnoncomputable section\n\nopen scoped BigOperators\n\nnamespace '+ns+n+'\n\n'+body+'\n\nend '+ns+n+'\n'
b=wrap('import RankFourTableIdentity','Base',lean_defs('base',base)+"""

def column (p : Fin 7 × Fin 7) (A B : ℂ) : ℂ :=
  ∑ k : Fin 7, (base p.1 p.2 k : ℂ) * A^k.val * B^(6-k.val)

def expanded (X Y A B : ℂ) : ℂ :=
  ∑ p : Fin 7 × Fin 7, X^p.1.val * Y^p.2.val * column p A B

/- Homogeneous numerator after factoring the positive (mn)^4. -/
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 32000 in
theorem base_identity (X Y A B : ℂ) :
    WastlundRankFourTableIdentity.hom (X+4) (Y+4) (((X+4)*(Y+4))*A) B =
      ((X+4)*(Y+4))^4 * expanded X Y A B := by
  unfold WastlundRankFourTableIdentity.hom WastlundRankFourFormula.falling
    WastlundRankFourFormula.g2 WastlundRankFourFormula.g3 WastlundRankFourFormula.g4
  norm_num [expanded, column, Fintype.sum_prod_type, Fin.sum_univ_succ, """+un('base')+"""] <;> ring""")
k=wrap('import Mathlib','Kernel',lean_defs('d',kernel)+"""

def spectral (k s : Fin 7) (w : ℂ) : ℂ :=
  (d k s 0 : ℂ) + (1-w)*((d k s 1 : ℂ) +
     ∑ l : Fin 5, (d k s ⟨l.val+2,by omega⟩ : ℂ)*w^(l.val+1))

/- Every homogeneous spectral monomial has seven Bernstein rows, independently
of the board dimensions. This is an exact identity in two complex variables. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem transform (k : Fin 7) (t w : ℂ) :
    ((430+431*t)*(1+2*w))^k.val * (1600*(1+t)*(2+w))^(6-k.val) =
      ∑ s : Fin 7, t^s.val * spectral k s w := by
  fin_cases k <;> norm_num [spectral, Fin.sum_univ_succ, """+un('d')+"""] <;> ring""")
(dst1,dst2)=(dest/'RankFourSharpBase.lean',dest/'RankFourSharpKernel.lean')
dst1.write_text(b);dst2.write_text(k)
data={'scheme':'two 7x7x7 integer bases and exact dot products','table_digest':digest.hexdigest(),
'minimum_integer_gap':mins[0],'minimum_nonsquare_alpha':mins[1],'base_sha256':sha256(b.encode()).hexdigest(),'kernel_sha256':sha256(k.encode()).hexdigest()}
(folder/'SHARP_BASIS_RECEIPT.json').write_text(json.dumps(data,indent=2)+'\n')
print(data)
