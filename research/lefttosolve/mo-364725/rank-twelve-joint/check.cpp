#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
constexpr int N=13,M=1<<N;
array<int,N> a{};array<int,17> mult{};
array<bitset<209>,M> sums;array<int,M> weight,sz,cost;
array<vector<int>,N+1> masks;
uint64_t total=0,profiles=0,stars=0,joint=0,tests=0;
array<uint64_t,17> starbad{},jointbad{},good{};
int missing=0;
constexpr int primes[]={2,3,5,7,11,13};
int h(int d){if(d==2||d==4)return 5;if(d==3)return 8;if(d<=8)return 11;return 12;}
struct Basis{array<int,N> b{};int rank=0;bool add(int x){while(x){int j=31-__builtin_clz((unsigned)x);if(b[j])x^=b[j];else{b[j]=x;++rank;return true;}}return false;}};
bool conditioned(int s,int t,const vector<int>& rows,int need){
 ++tests;Basis b;b.add(s);b.add(t);int c=cost[s]+cost[t];int once=s|t,twice=s&t;
 for(int v:rows){if(v==s||v==t||sz[v&s]>1||sz[v&t]>1)continue;
  twice|=once&v;once|=v;
  if(b.rank<need&&b.add(v))c+=cost[v];
  if(c+12-need>78)return false;
  if(b.rank==need&&twice==M-1)return true;
 }
 return false;
}
// 0: missing ordinary star; 1: missing conditioned star; 2: survives.
int check(){
 vector<int> forbidden;for(int p:primes)if(p>16/a.back()){
  int s=0;for(int i=0;i<N;++i)if(a[i]%p)s|=1<<i;
  if(sz[s]>=3)forbidden.push_back(s);
 }
 int reps=1;for(int i=1;i<N;++i)if(a[i]!=a[i-1])reps|=1<<i;
 vector<int> rows;array<vector<int>,N> hits;
 sums[0].reset();sums[0].set(0);weight[0]=0;
 for(int k=1;k<=11;++k)for(int mask:masks[k]){
  int i=__builtin_ctz((unsigned)mask),t=mask&(mask-1);weight[mask]=weight[t]+a[i];sums[mask]=sums[t]|(sums[t]<<a[i]);
  if(weight[mask]%2||!sums[mask].test(weight[mask]/2))continue;
  bool ok=true;for(int s:forbidden)if((mask&s)==s){ok=false;break;}if(!ok)continue;
  rows.push_back(mask);for(int bits=mask&reps;bits;bits&=bits-1)hits[__builtin_ctz((unsigned)bits)].push_back(mask);
 }
 int need=a.back()>8?12:11;
 int jointMissing=0;
 for(int bits=reps;bits;bits&=bits-1){int j=__builtin_ctz((unsigned)bits),bit=1<<j;bool star=false,ok=false;
  for(size_t si=0;si<hits[j].size()&&!ok;++si){int s=hits[j][si];
   bool canon=true;for(int i=1;i<N;++i)if(i!=j&&i-1!=j&&a[i]==a[i-1]&&(s&(1<<i))&&!(s&(1<<(i-1)))){canon=false;break;}if(!canon)continue;
   for(int t:hits[j])if((s&t)==bit){star=true;if(conditioned(s,t,rows,need)){ok=true;break;}}
  }
  if(!star){missing=bit;return 0;}if(!ok)jointMissing|=bit;
 }
 missing=jointMissing;return jointMissing?1:2;
}
void visit(){++total;int mx=a.back();if(!(mult[5]||mult[7]||mult[11]||mult[13]))return;int g=0;for(int v:a)g=gcd(g,v);if(g!=1)return;for(int d=2;d<=16;++d){int c=0;for(int j=d;j<=16;j+=d)c+=mult[j];if(c>13-h(d))return;}++profiles;
 int result=check();if(!result){++starbad[mx];return;}++stars;if(result==1){++jointbad[mx];if(jointbad[mx]<=5){cout<<"joint-excluded";for(int v:a)cout<<" "<<v;cout<<" missing";for(int i=0;i<N;++i)if(missing&(1<<i))cout<<" "<<a[i];cout<<"\n";}return;}++joint;++good[mx];
}
void rec(int i,int lo){if(i==N){visit();return;}for(int v=lo;v<=16;++v){a[i]=v;++mult[v];rec(i+1,v);--mult[v];}}
int main(){for(int m=1;m<M;++m){sz[m]=__builtin_popcount((unsigned)m);cost[m]=sz[m]*(sz[m]-1)/2;masks[sz[m]].push_back(m);}rec(0,2);cout<<"total "<<total<<" profiles "<<profiles<<" ordinary-star-surviving "<<stars<<" conditioned-star-surviving "<<joint<<" conditioned-tests "<<tests<<"\n";for(int i=2;i<=16;++i)cout<<"max "<<i<<" ordinary-rejected "<<starbad[i]<<" joint-rejected "<<jointbad[i]<<" surviving "<<good[i]<<"\n";}
