"""Independent signed-product calculation from exact Fisher result integers."""
import json,math
from pathlib import Path
D=Path(__file__).resolve().parents[2]/'general/ratio2/nonmatching/second-pairing'
def jacobi(a,n):
 assert n>0 and n%2
 a%=n;v=1
 while a:
  while a%2==0:
   a//=2
   if n%8 in (3,5):v=-v
  if a%4==n%4==3:v=-v
  a,n=n%a,a
 return v if n==1 else 0
out={}
for m,w in [(2277420,(-1,-1,-1)),(11248096,(1,-1,1)),(12894384,(1,1,-1))]:
 d=json.loads((D/f'result_{m}.json').read_text());N,r=d['rank_one_cyclic_norm'],d['rank_one_cyclic_residue'];F=d['finite_symbols_with_point_witness_flag'];S=d['complementary_ideal_smith_invariants']
 assert len(S)==15 and all(math.isqrt(x)**2==x for x in S)
 assert 0<r<N and math.gcd(r,N)==1 and len(F)==len(set((p,i)for p,i,s,bit in F))==22
 assert all(s in (-1,1) and b==1 for p,i,s,b in F) and len(d['real_symbols'])==3
 a=jacobi(r,N);b=math.prod(f[2]for f in F);c=math.prod(d['real_symbols'])
 assert (a,b,c)==w and a*b*c==d['pairing_sign']==-1
 out[m]=dict(cyclic_norm_decimal_digits=len(str(N)),square_Smith_entries=len(S),distinct_finite_witnesses=len(F),good=a,finite=b,real=c,total=a*b*c)
print(json.dumps(out,indent=2))
