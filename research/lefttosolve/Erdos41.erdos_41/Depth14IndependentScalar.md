# Independent depth-14 verification at 57/100

The earlier shifted-bitset computation in Depth14BitsetLowerBound.md is now independently corroborated by a scalar recursive enumerator. It explicitly inserts all new triple-sum classes, checks collisions across them, and rolls back the insertions; it neither shifts bitsets nor uses the earlier argument for omitting the cross-class check. The four subtrees at second entries 1,2,3,4 were independently executed in the local C++ runtime. The first entry is forced to zero by floor(57/100)=0.

Aggregate depth counts (depth 0 through 14):
```
1,1,4,40,666,13550,251348,3133909,19243602,41925787,22979760,2482360,35570,52,0
```
Total prefix visits: 90,066,650. All fifteen depth counts agree exactly with the earlier shifted-bitset search. In particular no depth-14 row exists at this rational threshold, so d14 > 57/100, independently reproduced computationally (not a Lean certificate). The depth-13 counts in subtrees 1,2,3,4 were 15,18,13,6, and each had zero terminal rows. Elapsed times were 101.29, 73.40, 83.35, 53.77 seconds respectively.

Correctness: a recursive call has a strictly increasing prefix with all unordered triple sums distinct, and used[s] is the indicator of its triple-sum set. By padding, the old pair sums are distinct for every nonempty prefix; for an empty prefix there are none. For an increasing candidate x, the complete new triple set splits into the old sums, x+old pair sums, 2x+old elements, and 3x. The first two lists are individually injective; the second new list is injective since old elements are distinct. The code rejects intersections with the old set and with any already inserted class, and undoes precisely the inserted entries. Each accepted child stores the new pair sums with repetition, including 2x. No legal candidate is skipped. The arrays suffice for depth 14 at this threshold: 3 floor(57*14^3/100)=4692<20000; at most 105 pairs occur. Integer arithmetic is exact.

Reproduction: save as depth14_scalar.cpp, compile g++ -O3 -march=native depth14_scalar.cpp -o depth14_scalar, and execute ./depth14_scalar 14 57 100 i for each i=1,2,3,4. Sum the counts with shared root and length-one prefix counted once rather than four times.

```cpp
#include <cstdint>
#include <cstdio>
#include <cstdlib>
static constexpr int MAX=20000;
int a[20], pairs[20][210], np[20], cap[20];
unsigned char used[MAX];
uint64_t nodes[20]; int depth, first=-1;
void dfs(int k){
 ++nodes[k];
 if(k==depth){for(int i=0;i<k;i++)printf("%d ",a[i]);puts("");return;}
 int lo=k?a[k-1]+1:0, hi=cap[k+1];
 if(k==1 && first>=0)lo=hi=first;
 for(int x=lo;x<=hi;++x){
  int j=0; const int *p=pairs[k];
  for(;j<np[k];++j) if(used[x+p[j]])break;
  if(j!=np[k])continue;
  for(j=0;j<np[k];++j)used[x+p[j]]=1;
  int i=0;
  for(;i<k;++i){int s=2*x+a[i];if(used[s])break;used[s]=1;}
  if(i==k && !used[3*x]){
    used[3*x]=1;a[k]=x;
    int t=0;for(int z=k;z>=0;--z)pairs[k+1][t++]=x+a[z];
    for(int z=0;z<np[k];++z)pairs[k+1][t++]=p[z];np[k+1]=t;
    dfs(k+1);used[3*x]=0;
  }
  for(int z=0;z<i;++z)used[2*x+a[z]]=0;
  for(j=0;j<np[k];++j)used[x+p[j]]=0;
 }
}
int main(int argc,char**argv){depth=atoi(argv[1]);int n=atoi(argv[2]),d=atoi(argv[3]);if(argc>4)first=atoi(argv[4]);for(int i=1;i<=depth;i++)cap[i]=n*i*i*i/d;if(3*cap[depth]>=MAX)return 2;dfs(0);for(int i=0;i<=depth;++i)printf("%d %llu\n",i,(unsigned long long)nodes[i]);}
```

The exact optimum at depth 14 and infinite unboundedness remain unknown. This verifies a finite lower bound only. The official desk lists depth 13 as its latest independently checked finite optimum; the root remains open. No root submission is justified.
