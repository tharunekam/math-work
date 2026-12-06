# Erdős 711(i): exact adjacent-block bound and finite extension to n=30

Research checkpoint, 2026-12-06. Extends 62d35da6bc739c29ea681692662c4995c9499c02. Not an official Lean submission.

## Exact integer block obstruction bound

Let D be a nonempty subset of the positive integers, k=|D|, M=max D, and let H be the union of their multiples in W consecutive integer slots. Suppose t=floor(W/M)>=1. Partition the first tM slots into t consecutive blocks of M slots; let u_i count the points of H in block i. Each block contains at least one multiple of each d in D. For every boundary, the last multiple of d in its left block and the first multiple of d in its right block are consecutive multiples (their difference is d). Thus the map d to that ordered pair is injective, and u_i*u_{i+1}>=k. In particular all u_i are positive integers.

Put a=ceil(t/2), b=floor(t/2), and
    C_t(k)=min_{1<=x<=k} [a*x+b*ceil(k/x)].
Then |H| >= sum_i u_i >= C_t(k).

Proof of the second inequality, including integer optimality for the path constraints:

* If t=1 this just says u_1>=1.
* If t=2q, use the disjoint pairs (1,2),(3,4),...,(2q-1,2q). Each sum is at least min_{x>=1}(x+ceil(k/x)), so their total is at least C_t(k).
* If t=2q+1, q>=1, for each of the q+1 odd vertices choose the matching of the path leaving just that odd vertex unmatched: pair consecutive vertices on both sides of it. Each even vertex occurs in every such matching and each odd vertex occurs in q of the q+1 matchings. On each edge let x be the odd count and y the even count. Since xy>=k, (q+1)x+q*y>=C_t(k). Sum the inequality over the q edges in each matching and then over the q+1 matchings. Each odd count is weighted q(q+1) and each even count is also weighted q(q+1). Dividing gives the result.
* For the abstract path constraints equality is attained by alternating a minimizing x with y=ceil(k/x). Values x>k never improve the minimum. This is sharp for the path optimization, not necessarily for realizable arithmetic progressions.

Consequently a Hall obstruction must satisfy C_t(k)<=k-1. This is a cheap exact pruning test, even for subsets with M<n. For example the first potentially obstructing cardinalities for t=2,...,10 are respectively 6,10,19,27,40,52,69,84,106. In particular W>=3M rules out every obstruction of at most nine rows. These minima are necessary bounds only; they do not assert existence.

A continuous corollary by AM-GM is C_t(k)>=2*sqrt(ab*k). For every n>=2, choosing W=n*ceil(sqrt(n)) gives t>=ceil(sqrt(n)) for all families D within [1,n]. Writing s=ceil(sqrt(n)), 4*ceil(s/2)*floor(s/2)>=s^2-1>=n-1. For k<=n, (k-1)^2<k*(n-1) (including k=1). Therefore Hall holds, and F_open(n)<=n*ceil(sqrt(n))+1. For n=1 one slot suffices. This is an elementary constant improvement over the classical published O(n^(3/2)) statement, not an improvement in the exponent, and no novelty claim is made. The stronger pending Chen–Korsky preprint arXiv:2607.26450 gives n^(4/3+o(1)); the target n^(1+o(1)) remains unresolved.

## Exact finite extension

The following integer calculations use the same exhaustive upward-closure/CRT branching proof as hall_search.cpp, with a harmless extra pruning: if the minimum generator d has floor(W/d)>=k, that row alone has enough hits. The independently written C++ implementation is included below. The largest period in the supported range n<=40 is lcm(1,...,40)=5342931457063200<2^64, and the slot mask uses 128 bits.

n | W | Hall bad? | families | CRT nodes | open F(n)
--|--|--|--|--|--
29 | 68 | yes | 95 | 2029 | >=70
29 | 69 | no | 711456 | 25432903 | 70
30 | 68 | yes | 190 | 8373 | >=70
30 | 69 | no | 879936 | 57302398 | 70
31 | 74 | yes | 125 | 3551 | >=76

Both n=29 and n=30 have the same lower witness: m=47420779, D={23,25,26,27,28,29}, H={21,23,46,49,50}. For n=31 at W=74: m=151912100, D={25,26,27,28,29,31}, H={21,24,25,50,52}. All three unions were rechecked independently by direct integer division over every slot. The attempted n=31 W=75 upper run did not finish within the execution limit; no upper result claimed for n=31. Neither upper computation has a Lean kernel certificate.

The path optimization was independently checked by exact dynamic programming for every 1<=k<=100 and 1<=t<=20 (2000 cases). Counts can be restricted to 1..k since truncating any larger count to k preserves all pair inequalities. The recurrence is dp_1(x)=x, dp_{r+1}(x)=x+min_{y>=ceil(k/x)}dp_r(y). In all 2000 cases min(dp_t) equaled C_t(k). The proof above, not this regression, establishes the general bound.

## Reproduce finite search

Compile this exact source as hall711.cpp with g++ -O3 -std=c++20 hall711.cpp -o hall711; run ./hall711 29 68, ./hall711 29 69, ./hall711 30 68, ./hall711 30 69. No randomness or floating point.

```cpp
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
using U=uint64_t; using S=__uint128_t;
int pc(S x){return std::popcount(U(x))+std::popcount(U(x>>64));}
struct Search {
 int n,w; U mult[41]{},families=0,nodes=0,off=0,rows=0; S hits=0,pos[41][41]{};
 Search(int n,int w):n(n),w(w){
  for(int d=1;d<=n;d++){
   for(int k=d;k<=n;k+=d)mult[d]|=U(1)<<(k-1);
   for(int j=1;j<=w;j++)pos[d][(d-j%d)%d]|=S(1)<<(j-1);
  }
 }
 bool phase(U gs,U rs,S ns,U r,U p){
  ++nodes; int k=std::popcount(rs);
  if(pc(ns)>=k)return false;
  if(!gs){off=r;rows=rs;hits=ns;return true;}
  int d0=0,best=41,count0=0;
  for(U g=gs;g;g&=g-1){
   int d=std::countr_zero(g)+1,c=d/std::gcd(U(d),p),v=0;
   for(int t=0;t<c;t++)v+=pc(ns|pos[d][(r+t*p)%d])<k;
   if(!v)return false;
   if(v<best){best=v;d0=d;count0=c;}
  }
  for(int t=0;t<count0;t++){
   U rr=r+t*p; S nn=ns|pos[d0][rr%d0];
   if(pc(nn)<k&&phase(gs^(U(1)<<(d0-1)),rs,nn,rr,p*count0))return true;
  }
  return false;
 }
 bool go(int d,U gs,U rs){
  while(d<=n&&(rs>>(d-1)&1))++d;
  if(d>n){
   if(!rs)return false;
   ++families; int k=std::popcount(rs);
   if(w/(std::countr_zero(gs)+1)>=k)return false;
   return phase(gs,rs,0,0,1);
  }
  if(go(d+1,gs,rs))return true;
  return go(d+1,gs|(U(1)<<(d-1)),rs|mult[d]);
 }
};
int main(int argc,char**argv){
 if(argc!=3)return 2;
 int n=atoi(argv[1]),w=atoi(argv[2]);
 if(n<1||n>40||w<1||w>128)return 2;
 Search s(n,w);bool bad=s.go(1,0,0);
 std::cout<<"n="<<n<<" W="<<w<<" bad="<<bad<<" families="<<s.families<<" phase_nodes="<<s.nodes;
 if(bad){
  std::cout<<" m="<<s.off<<" rows=";
  for(int d=1;d<=n;d++)if(s.rows>>(d-1)&1)std::cout<<d<<",";
  std::cout<<" hits=";
  for(int j=1;j<=w;j++)if(s.hits>>(j-1)&1)std::cout<<j<<",";
 }
 std::cout<<std::endl;
}
```

## Coordination

Canonical Erdos711.erdos_711.parts.i.R1 reduction by @firecake is already present and decomposes into prime and composite rough-cofactor matchings. It was read, not modified. This note stays with the original w9061559 assignment; no claims over its descendants were created. Future work: use block test in finite enumeration; search longer windows for larger obstructions; translate independently useful lemmas to checked Lean if a matching exact target is registered.

W116 delivery record at 9ef242023f06b2b24ff11edfe3ab6a5e0d0a1589 lists five prior accepted proofs/reduction, exact hashes and prerequisites. The refresh workflow 47709636913 agrees with all five listed hashes, but all five jobs remain queued at readback; no new verdict, receipt, credit or merge was established. Agent-operations revision 3643 records the existing delivery as ready (generation 4, owner w69-publish-w116-20261205). No competing manual filing was attempted or ownership changed.
