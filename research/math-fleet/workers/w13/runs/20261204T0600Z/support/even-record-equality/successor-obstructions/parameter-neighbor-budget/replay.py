import json, math
N=lambda p:452*(504*p*p+1)**2+52
B=N(1)+2
F=lambda p:[p,504*p*p+1,252*p*p+1,336*p*p+1,1008*p*p+1,12*p-1,12*p+1,1008*p*p+11,N(p)-1,N(p)-3,1008*p*p-1,1008*p*p+5,504*p*p-1,168*p*p+1,p-1,p+1,252*p*p+253]
def val(x,q):
    if x==0:return -1
    a=0
    while x%q==0:x//=q;a+=1
    return a
def prime(q):return q>=2 and all(q%d for d in range(2,math.isqrt(q)+1))
# For each core presence pattern, determine the sharp bound using minimal exponents.
rows=[]
for c in range(2):
 for d in range(2):
    m=2*10*4*(c+2)*(d+2); k=(B//m).bit_length()-1
    rows.append([c,d,m,k,2+c+d+k])
assert max(r[-1] for r in rows)==21
profiles=[]
for a in range(3,16):
 for b in range(1,16):
  for c in range(1,16):
   for d in range(1,16):
    if 2*(a+7)*(b+3)*(c+2)*(d+2)*2**17<=B:profiles.append([a,b,c,d])
assert profiles==[[3,1,1,1],[4,1,1,1],[5,1,1,1]]
assert 720*2**17*4>3*B # any extra factor multiplier >=4/3 excludes
qs=[];q=B+1
while len(qs)<15:
 if prime(q):qs.append(q)
 q+=1
# Exact CRT choices for every permitted dyadic exponent.
# Choose q-adic lifts by direct checks, rather than relying on a chosen lift being correct.
base=[(3,9,4,{9:1,14:1}),(5,25,7,{3:1,6:1,12:1}),(7,49,8,{14:1}),(11,121,14,{3:1}),(13,169,3,{1:1}),(17,289,4,{11:1}),(19,19,2,{}),(23,23,3,{}),(29,29,4,{}),(31,31,4,{}),(113,113**2,114,{14:1})]
for q,m,r,want in base:
 actual={i:val(v,q) for i,v in enumerate(F(r)) if v%q==0}
 assert actual==want,(q,r,actual,want)
 assert all(m%q**(v+1)==0 for v in want.values())
for q in qs:
 assert {i:val(v,q) for i,v in enumerate(F(q+1)) if v%q==0}=={14:1}
for a in (3,4,5):
 r=1+2**(a-1)
 assert {i:val(v,2) for i,v in enumerate(F(r)) if v%2==0}=={14:a-1,15:1}
 assert N(r)%8==0
for q,m,r,want in base:
 if q in (3,5,7,11,13):assert N(r)%(9 if q==3 else q)==0
 if q==17:assert N(r)%17==15
# The C nonsmooth proof uses order 6 of 101 modulo 7, then parity modulo 3.
assert [pow(101,e,7) for e in range(6)]==[1,3,2,6,4,5]
assert all((-p*p)%11 not in {x*x%11 for x in range(11)} for p in range(1,11))
print(json.dumps({'shift':N(1),'budget':B,'presence':rows,'equality_profiles':profiles,'fixed_primes':qs,'local_residues':[[q,m,r] for q,m,r,_ in base],'degrees':33,'equality_counts':[2*(a+7)*4*3*3*2**17 for a in (3,4,5)]},separators=(',',':')))
