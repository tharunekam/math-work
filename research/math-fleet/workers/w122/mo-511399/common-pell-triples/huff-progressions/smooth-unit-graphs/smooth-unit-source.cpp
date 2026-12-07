#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>
using U=uint64_t;
using namespace std;
const U primes[]={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53};
int main(int argc,char**argv){
  if(argc!=4)return 2;
  int n=stoi(argv[1]); U cap=stoull(argv[2]); int N=1<<n;
  vector<vector<U>> buckets(N); unordered_map<U,int> smooth; 
  auto build=[&](auto&& rec,int j,U t,int m)->void{
    if(j==n){buckets[m].push_back(t);smooth[t]=m;return;}
    rec(rec,j+1,t,m);
    while(t<=cap/primes[j]){t*=primes[j];rec(rec,j+1,t,m|(1<<j));}
  };build(build,0,1,0);
  set<pair<U,U>> result; U work=0;
  for(int l=0;l<N;l++)for(int r=l;r<N;r++){
    if(l&r)continue;
    int cnt1=__builtin_popcount((unsigned)l),cnt2=__builtin_popcount((unsigned)r);
    if(n-cnt1-cnt2<max(cnt1,cnt2))continue;
    for(U a:buckets[l])for(U b:buckets[r]){
      ++work;
      if(a+b<=cap&&smooth.count(a+b))result.emplace(min(a,b),max(a,b));
      U hi=max(a,b),lo=min(a,b),dif=hi-lo;
      if(dif>0&&smooth.count(dif))result.emplace(min(lo,dif),max(lo,dif));
    }
  }
  ofstream out(argv[3]); for(auto [a,b]:result)out<<a<<' '<<b<<'\n';
  cerr<<"n="<<n<<" cap="<<cap<<" smooth="<<smooth.size()<<" pair_visits="<<work<<" abc="<<result.size()<<"\n";
}