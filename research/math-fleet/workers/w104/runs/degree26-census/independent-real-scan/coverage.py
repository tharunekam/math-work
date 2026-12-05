import json, math
Q=8192;B=Q-1;C=Q+1;M=Q*Q-1
def can(d,n,mod):return min((d<<i)%mod for i in range(n))
def inv(d):return can(pow(d,-1,M),26,M)
def rows(f):return [list(map(int,l.split())) for l in open(f) if l.strip() and not l.startswith('#')]
g=json.load(open('ground.json')); p=g['poly']; pos={d for d,_ in g['positive']}; neg={d for d,_ in g['negative_witnesses']}
assert pos.isdisjoint(neg) and pos|neg=={can(d,13,B) for d in range(1,B)}
def mul(a,b):
 r=0
 while b:
  if b&1:r^=a
  b>>=1;a<<=1
  if a&Q:a^=p
 return r
def power(a,d):
 r=1
 while d:
  if d&1:r=mul(r,a)
  d>>=1;a=mul(a,a)
 return r
for d,w in g['negative_witnesses']:
 s={x^b for x in w for b in (0,1)};assert len(s)==6 and len({power(x,d)^power(x^1,d) for x in s})==1
# Ground positives are not assumed for upper bound; all lifts of every nonexcluded ground orbit included.
cs={can(d,26,M) for b in pos for d in range(b,M,B) if math.gcd(d,M)==1}
r=rows('real_exclusions.tsv'); R={d for d,*_ in r}; S={d for d, in rows('real_survivors.tsv')};assert len(r)==len(R) and R.isdisjoint(S) and R|S==cs
T={d for d, in rows('classical.tsv')}; assert len(T)==25 and T<=S
r=rows('residual_exclusions.tsv'); X=set()
for d,e,*_ in r:
 assert e==inv(d) and d not in X and e not in X;X.update((d,e))
assert X.isdisjoint(T) and X|T==S
r=rows('positive_spectra.tsv'); Y=set()
for d,e,n0,n2,n4 in r:
 assert e==inv(d) and d not in Y and e not in Y and n0+n2+n4==Q*Q and n2*2+n4*4==Q*Q and n4>0;Y.update((d,e))
assert Y==T
assert len(cs)==len(pos)*2730
# Every unit orbit has length 26 since 2 has order 26 modulo M.
assert all(pow(2,k,M)!=1 for k in range(1,26))
N=2*2730*8190//26
assert N==len(neg)*2730+len(R)+len(X)+len(T)
print('ground negatives',len(neg),'ground inputs checked',6*len(neg),'ground candidates',len(pos))
print('ambient total',N,'ground-descended exclusions',len(neg)*2730,'real exclusions',len(R),'remaining exclusions including inverse',len(X),'positive orbits',len(T),'complete direct positive spectra',len(r))
