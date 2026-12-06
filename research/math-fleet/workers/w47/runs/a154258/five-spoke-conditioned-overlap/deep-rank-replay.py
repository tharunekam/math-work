"""W47: exact deeper split-period ranks; nine high supports in both parities.
December 6 UTC. Supporting theorem, not proof of A154258.

The earlier ADAPTIVE-BASE.md already settles six even/seven odd. Preserve
its period/support hypotheses and adaptive singleton alphabets. This program
tightens every pair/triple/quadruple rank via exact progression-prime
sieve and Lucas quotient gcd, keeps the prior quintuple bounds, and checks
all induced restrictions and all 56 five-tuples. The minimum nine-high
polynomials are 957/189658 (even) and 9657/230299 (odd). Strict positivity
of induced restrictions implies positivity after any support deletion
by the independence-polynomial recurrence of RECOVERY.md.
This excludes all nine-high patterns, arbitrary singleton/pair supports,
and an unrestricted disjoint triple. No covering-prime magnitude bound.
A negative tenth polynomial is not a genuine cover. No kernel verdict.

Replay: python3 deep-rank-replay.py (matching certificate).
For full exact rank regeneration: python3 deep-rank-replay.py --rank
(the C++ compiler and libgmp-dev must be installed).
Original complete four and combined pair/triple logs are separately archived;
the unified C++ source was checked on representative groups. Its SHA256
is 072459df354ddca1f79eb3a7c54a50c814e4858a1fcbf1826b6d0d2e233298fb.
Raw prior rank receipt SHA256:
11bf8105d68bae766591b4eba605216a5f97da9eeef2bf96b4c7aaa3955cb229.
Original run logs SHA256:
four 044606a36c04a135921666610cc984a90345a2484f40fffc843db50d809c2f56
small 950fc8c67fb8658a973c091f587b2e2fc7c7adbbe07bf4f5c4b46f32a07d8a61
tail a46ff83521537fd1fe893bdc19c44f34e3d763d5d9e7e86361f83de1c70e00c7

Proof of rank step: exact-period 2D or 6D prime divides respective
primitive Lucas quotient N and satisfies p=1 mod h and p=1 or 4 mod 5.
For each small prime ell not dividing h, sieve j=-h^{-1} mod ell,
restoring h*j+1=ell. All composites have a divisor <=sqrt(2hJ+1).
The gcd with the product of primes through J identifies every eligible
small divisor. Remove their full powers. If the first k+1 tail primes
have product greater than the remaining N, at most k tail primes divide
it, even beyond the finite sieve. This is an exact unbounded rank cap.
J=3 million for sizes 2,3; 1 million for size 4. No probable primality.
"""
from itertools import combinations
from fractions import Fraction as F
from math import prod
import hashlib,sys,subprocess,tempfile,pathlib
V=(7,11,13,17,19,23,29,31)
RAW={
2:"2,3,1,3,3,4,2,5,4,6,3,7,4,7,3,5,4,7,4,8,4,10,6,12,8,12,4,8,5,10,6,11,7,14,8,15,6,12,8,15,10,19,10,20,8,17,11,21,12,22,13,25,14,27,18,35",
3:"15,29,20,38,23,43,27,52,34,66,37,70,24,46,27,51,32,63,41,79,44,84,35,68,43,83,54,104,58,111,48,93,60,116,65,124,73,141,79,151,99,190,39,76,44,85,53,102,68,129,72,138,58,111,71,135,90,170,95,182,79,151,100,190,106,203,120,231,129,247,163,312,69,133,84,161,106,203,113,217,94,180,119,228,127,243,144,276,154,295,194,372,124,238,156,300,167,320,190,364,203,389,256,492,213,409,227,436,287,550,348,667",
4:"228,437,256,490,310,594,391,749,418,801,337,646,409,784,516,989,551,1057,458,878,578,1107,617,1184,701,1344,749,1436,945,1812,402,770,487,935,615,1179,657,1260,546,1048,689,1321,736,1411,836,1602,893,1712,1127,2161,720,1382,909,1743,972,1863,1102,2115,1179,2260,1486,2852,1235,2370,1320,2532,1665,3196,2020,3878,658,1262,798,1531,1007,1931,1076,2064,894,1715,1128,2164,1205,2312,1369,2626,1462,2806,1845,3541,1180,2264,1488,2856,1591,3052,1806,3466,1930,3704,2434,4675,2023,3883,2162,4150,2727,5236,3308,6354,1407,2700,1774,3406,1897,3640,2153,4133,2301,4417,2902,5574,2411,4630,2577,4949,3251,6244,3944,7577,3182,6112,3401,6533,4291,8242,5205,10001,5830,11203",
5:"12903,15537,19367,20653,17298,21619,23036,25968,27691,34596,22569,28155,30039,33882,36109,45182,37774,40290,50328,60740,26662,33323,35500,40122,42815,53449,44774,47679,59715,71810,58463,62313,77893,93824,104687,42814,53443,57017,64405,68624,86000,71793,76590,95793,115641,93814,100028,125284,151010,168679,111255,118735,148425,178978,199711,261272"}
rows={}
for k in RAW:
    nums=list(map(int,RAW[k].split(',')));ss=list(combinations(V,k));width=1 if k==5 else 2
    assert len(nums)==len(ss)*width
    for i,s in enumerate(ss):rows[s]=tuple(nums[i*width:(i+1)*width])
R={s:sum(v) for s,v in rows.items()};assert len(R)==210
for name,a in [('even',(7,11,12,17,19,23,28,31)),('odd',(7,11,13,17,19,23,28,31))]:
    A=dict(zip(V,a))
    def w(s):return F(R[s],prod(A[q] for q in s))
    def rem(u,s):return tuple(q for q in u if q not in s)
    def L(u):
        if not u:return F(1)
        return L(u[1:])-sum(w(e)*L(rem(u,e)) for e in combinations(u,2) if u[0] in e)
    def z(u,k):
        costs=sorted((w(s)*L(rem(u,s)) for j in (3,4,5) for s in combinations(u,j)),reverse=True)
        return L(u)-sum(costs[:k])
    assert all(z(u,16)>0 for k in range(5) for u in combinations(V,k))
    low=min((z(u,9),u) for u in combinations(V,5))
    assert low[0]==(F(957,189658) if name=='even' else F(9657,230299))
    print(name,low,'complement',min(z(u,16) for u in combinations(V,3)),
          'tenth',min((z(u,10),u) for u in combinations(V,5)),flush=True)

CPP=r"""// Exact four-spoke rank budget by AP prime sieve + gcd with primitive Lucas quotient.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <cmath>
using namespace std;
using U=unsigned long;
U J=3000000;
const array<int,8> V={7,11,13,17,19,23,29,31};
vector<int> primes;
void init(){int N=2200000;vector<bool>a(N+1,true);a[0]=a[1]=false;for(int i=2;i<=N;i++)if(a[i]){primes.push_back(i);if(i<=N/i)for(int j=i*i;j<=N;j+=i)a[j]=false;}}
U inv(U a,U p){long t=0,nt=1,r=p,nr=a;while(nr){long q=r/nr;long z=t-q*nt;t=nt;nt=z;z=r-q*nr;r=nr;nr=z;}assert(r==1);return t<0?t+p:t;}
vector<U> candidates(U h,U maxj){assert(primes.back()*U(primes.back())>=h*maxj+1);vector<bool>a(maxj+1,true);a[0]=false;for(U p:primes){if(p*p>h*maxj+1)break;if(h%p==0)continue;U j=(p-inv(h%p,p))%p;for(U i=j;i<=maxj;i+=p)a[i]=false;if((p-1)%h==0&&(p-1)/h<=maxj&&(p-1)/h>0)a[(p-1)/h]=true;}
 vector<U> out;for(U j=1;j<=maxj;j++)if(a[j]){U p=h*j+1;if(p%5==1||p%5==4)out.push_back(p);}return out;}
mpz_class luc(U n){mpz_class x;mpz_lucnum_ui(x.get_mpz_t(),n);return x;}
mpz_class primitive(const vector<int>&S,int m){mpz_class a=1,b=1;for(int mask=0;mask<(1<<S.size());mask++){U d=m;for(int j=0;j<(int)S.size();j++)if(mask>>j&1)d*=S[j];if((S.size()-__builtin_popcount((unsigned)mask))%2)b*=luc(d);else a*=luc(d);}assert(mpz_divisible_p(a.get_mpz_t(),b.get_mpz_t()));return a/b;}
mpz_class product(const vector<U>&c,size_t l,size_t r){if(l==r)return 1;if(r-l==1)return mpz_class(c[l]);size_t m=(l+r)/2;return product(c,l,m)*product(c,m,r);}
int bound(mpz_class N,U h){auto c=candidates(h,2*J);size_t cut=upper_bound(c.begin(),c.end(),h*J+1)-c.begin();mpz_class z=product(c,0,cut),g;mpz_gcd(g.get_mpz_t(),N.get_mpz_t(),z.get_mpz_t());int found=0;cout<<" [";for(size_t j=0;j<cut&&g>1;j++){U p=c[j];if(mpz_divisible_ui_p(g.get_mpz_t(),p)){++found;cout<<p<<",";g/=p;while(mpz_divisible_ui_p(N.get_mpz_t(),p))N/=p;}}assert(g==1);size_t lo=cut,hi=c.size();assert(product(c,cut,hi)>N);while(hi-lo>1){size_t m=(lo+hi)/2;if(product(c,cut,m)<=N)lo=m;else hi=m;}cout<<"] "<<cut<<" "<<lo-cut<<" "<<c[lo]<<" "<<mpz_sizeinbase(N.get_mpz_t(),2);return found+lo-cut;}
int main(int argc,char**argv){init();int k=stoi(argv[1]);J=(k==4?1000000:3000000);int low=(argc>2?stoi(argv[2]):0),high=(argc>3?stoi(argv[3]):255);assert(k>=2&&k<=4);for(int mask=low;mask<=high;mask++){if(__builtin_popcount((unsigned)mask)!=k)continue;vector<int>S;U D=1;for(int i=0;i<8;i++)if(mask>>i&1){S.push_back(V[i]);D*=V[i];cout<<V[i]<<",";}mpz_class n=primitive(S,1),n6=primitive(S,3);assert(mpz_divisible_p(n6.get_mpz_t(),n.get_mpz_t()));int r1=bound(n,2*D),r2=bound(n6/n,6*D);cout<<" R "<<r1<<" "<<r2<<" "<<r1+r2<<endl;}}
"""
assert hashlib.sha256(CPP.encode()).hexdigest()=="072459df354ddca1f79eb3a7c54a50c814e4858a1fcbf1826b6d0d2e233298fb"
if '--rank' in sys.argv:
    with tempfile.TemporaryDirectory() as tmp:
        src=pathlib.Path(tmp)/'rank.cpp';exe=pathlib.Path(tmp)/'rank';src.write_text(CPP)
        subprocess.run(['g++','-O3',str(src),'-lgmpxx','-lgmp','-o',str(exe)],check=True)
        seen=set()
        for k in (2,3,4):
            with open(f'rank-{k}.log','w') as f:
                subprocess.run([str(exe),str(k)],stdout=f,check=True)
            for line in open(f'rank-{k}.log'):
                s=tuple(map(int,line.split(' [')[0].strip(',').split(',')))
                a,b,c=map(int,line.split(' R ')[1].split())
                assert s not in seen and rows[s]==(a,b) and c==a+b
                seen.add(s)
        assert len(seen)==154
        print('PASS all 308 exact period rank caps')
