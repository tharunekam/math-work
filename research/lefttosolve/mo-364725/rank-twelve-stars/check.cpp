#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
constexpr int N=13,M=1<<N;
array<int,N> a{};array<int,17> mult{};
array<bitset<209>,M> sums;array<int,M> weight;
array<vector<int>,N+1> masks;
uint64_t total=0,profiles=0,low=0,high=0,lowFail=0,highFail=0;
array<uint64_t,17> good{},bad{};
int missing=0;
constexpr int primes[]={2,3,5,7,11,13};
int h(int d){if(d==2||d==4)return 5;if(d==3)return 8;if(d<=8)return 11;return 12;}
bool check(){
 vector<int> forbidden;for(int p:primes)if(p>16/a.back()){
  int s=0;for(int i=0;i<N;++i)if(a[i]%p)s|=1<<i;
  if(__builtin_popcount((unsigned)s)>=3)forbidden.push_back(s);
 }
 int todo=1;for(int i=1;i<N;++i)if(a[i]!=a[i-1])todo|=1<<i;
 array<vector<int>,N> rows;
 sums[0].reset();sums[0].set(0);weight[0]=0;
 for(int k=1;k<=11;++k)for(int mask:masks[k]){
  int i=__builtin_ctz((unsigned)mask),t=mask&(mask-1);weight[mask]=weight[t]+a[i];sums[mask]=sums[t]|(sums[t]<<a[i]);
  if(!(mask&todo)||weight[mask]%2||!sums[mask].test(weight[mask]/2))continue;
  bool ok=true;for(int s:forbidden)if((mask&s)==s){ok=false;break;}if(!ok)continue;
  for(int bits=mask&todo;bits;bits&=bits-1){
   int j=__builtin_ctz((unsigned)bits),bit=1<<j;bool pair=false;
   for(int v:rows[j])if((v&mask)==bit){pair=true;break;}
   if(pair){todo^=bit;if(!todo)return true;}else rows[j].push_back(mask);
  }
 }
 missing=todo;return false;
}
void visit(){++total;int mx=a.back();if(!(mult[5]||mult[7]||mult[11]||mult[13]))return;int g=0;for(int v:a)g=gcd(g,v);if(g!=1)return;for(int d=2;d<=16;++d){int c=0;for(int j=d;j<=16;j+=d)c+=mult[j];if(c>13-h(d))return;}++profiles;if(mx<=8)++low;else ++high;
 if(!check()){cout<<"excluded";for(int v:a)cout<<" "<<v;cout<<" missing";for(int i=0;i<N;++i)if(missing&(1<<i))cout<<" "<<a[i];cout<<"\n";++bad[mx];if(mx<=8)++lowFail;else ++highFail;}else ++good[mx];
}
void rec(int i,int lo){if(i==N){visit();return;}for(int v=lo;v<=16;++v){a[i]=v;++mult[v];rec(i+1,v);--mult[v];}}
int main(){for(int m=1;m<M;++m)masks[__builtin_popcount((unsigned)m)].push_back(m);rec(0,2);cout<<"total "<<total<<" profiles "<<profiles<<" rejected "<<lowFail+highFail<<"\n";cout<<"low "<<low<<" rejected "<<lowFail<<" high "<<high<<" rejected "<<highFail<<"\n";for(int i=2;i<=16;++i)cout<<"max "<<i<<" rejected "<<bad[i]<<" surviving "<<good[i]<<"\n";}
