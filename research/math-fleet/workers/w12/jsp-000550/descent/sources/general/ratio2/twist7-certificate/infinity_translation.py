"""Specialized nontrivial translations on the first and simultaneous second half covers."""
from itertools import permutations,combinations
p=102829;t=40028;rs=[13778,30392,43043,55425,60542,93878]
def D(x):return 9*x**6+32*x**5-100*x**3+32*x+36
def prime(p):return p>1 and all(p%d for d in range(2,int(p**.5)+1))
assert prime(p) and pow(t,5,p)==2 and all(D(r)%p==0 for r in rs) and len(set(rs))==6
sq={r*r%p:r for r in range((p+1)//2)};u=[(t-r)*pow((2-r)%p,-1,p)%p for r in rs]
assert len({v in sq for v in u})==1
c=1 if u[0]in sq else next(v for v in range(2,p)if v not in sq)
h=[sq[c*v%p]for v in u]
I=range(6)
flags=[]
for four in combinations(I,4):
 a,*other=four
 for b in other:
    j,k=sorted(set(four)-{a,b})
    flags.append(((a,j),(a,k),(b,j),(b,k)))
assert len(flags)==45
def mask(H):
 edges={(i,j):(H[i]+H[j])%p for i in I for j in I if i!=j}
 assert all(edges.values())
 return sum((sum(edges[i,j]not in sq for i,j in f)%2)<<k for k,f in enumerate(flags))
def independent(L,z):
 while z and z.bit_length()in L:z^=L[z.bit_length()]
 if z:L[z.bit_length()]=z
def translate(par):
 piv={}
 for perm in permutations(I):
    H=[h[i]for i in perm];H[0]=(-1)**par*H[0];base=mask(H)
    for a,b in combinations(I,2):
        hp=H.copy();hp[a]=-hp[a];hp[b]=-hp[b];independent(piv,mask(hp)^base)
    if len(piv)==9:break
 assert len(piv)==9
 return sorted(piv.values())
print('SECOND',p,t,c,h,translate(0),translate(1))
p=4679;t=315;rx=[r for r in range(p)if D(r)%p==0];assert prime(p) and pow(t,5,p)==2 and len(rx)==6
leg=[pow((t-r)*pow(2-r,-1,p)%p,(p-1)//2,p)for r in rx]
assert len(set(leg))==2
print('FIRST',p,t,rx,leg)
