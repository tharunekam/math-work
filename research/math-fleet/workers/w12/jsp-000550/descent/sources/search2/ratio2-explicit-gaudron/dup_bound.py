"""A universal height bound for genus-two duplication from the defining degree and 135 independent exact rows."""
import ast,itertools,json,math
from pathlib import Path
from functools import reduce
HERE=Path(__file__).resolve().parent
def main():
 pairs={}
 for line in (HERE/'dup_samples.txt').read_text().splitlines():
  raw,tar=ast.literal_eval(line.removeprefix('SAMPLE '))
  u,v=tuple(raw),tuple(tar)
  assert all(isinstance(x,int)for x in u+v) and math.gcd(*u)==math.gcd(*v)==1
  assert pairs.setdefault(u,v)==v
 mon=list(itertools.combinations_with_replacement(range(4),4))
 assert len(mon)==35
 rows=[]
 for u,v in pairs.items():
  a=[math.prod(u[i]for i in term)for term in mon]
  base=min((j for j in range(4)if v[j]),key=lambda j:abs(v[j]))
  for j in range(4):
   if j==base:continue
   row=[0]*140
   row[j*35:j*35+35]=[v[base]*x for x in a]
   row[base*35:base*35+35]=[-v[j]*x for x in a]
   d=math.gcd(*row)
   row=[x//d for x in row]
   rows.append((sum(x*x for x in row),row))
 prime=65537;basis={};squared_bound=1
 for n,row in sorted(rows,key=lambda x:x[0]):
  w=[x%prime for x in row]
  for k,b in sorted(basis.items()):
   if w[k]:
    m=w[k];w=[(x-m*y)%prime for x,y in zip(w,b)]
  if not any(w):continue
  k=next(i for i,x in enumerate(w)if x);m=pow(w[k],-1,prime)
  basis[k]=[x*m%prime for x in w];squared_bound*=n
  if len(basis)==135:break
 assert len(basis)==135
 hbits=(squared_bound.bit_length()+1)//2
 # h(2P) <=4h(P) + log(35*2^hbits) for all algebraic Kummer P.
 # Use log2 < 7/10, log35 < 4.
 c=(7*hbits+39)//30+2
 # Then |kappa(D_a)|, using a^5=2 and z=5(a³−2), fourth=32a²+48a³−60
 # Every conjugate satisfies |a|<6/5, all coordinates algebraic integers first nonzero 1.
 assert 32*36*5+48*216+60*125<200*125
 # log200<6, hence hhat(2D_a) < 4*(6+c).
 return dict(rational_kummer_inputs=len(pairs),linear_columns=140,certified_exact_rank=len(basis),
             rank_prime=prime,coefficient_height_upper_binary_exponent=hbits,
             universal_upper_for_hat_height_minus_kummer_height=c,
             pole_canonical_height_at_double_upper=4*(6+c))
if __name__=='__main__':print(json.dumps(main(),indent=2))
