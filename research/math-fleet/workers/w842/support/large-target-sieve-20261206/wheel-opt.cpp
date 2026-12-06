#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
int main(int argc,char**argv){
 int last=argc>1?stoi(argv[1]):17, limit=argc>2?stoi(argv[2]):1549;
 vector<int> ps; for(int p=2;p<limit;p++){bool prime=true;for(int q:ps){if(q*q>p)break;if(p%q==0){prime=false;break;}}if(prime)ps.push_back(p);}
 int Q=1; for(int p:ps)if(p<=last)Q*=p;
 vector<int> pref(2*Q+1);vector<uint8_t> b(Q,1);for(int p:ps)if(p<=last)for(int i=0;i<Q;i+=p)b[i]=0;
 for(int i=0;i<2*Q;i++)pref[i+1]=pref[i]+b[i%Q];
 map<int,pair<int,int>> memo;
 auto range=[&](int w){auto it=memo.find(w);if(it!=memo.end())return it->second;int rest=w%Q,lo=rest,hi=0;for(int i=0;i<Q;i++){int c=pref[i+rest]-pref[i];lo=min(lo,c);hi=max(hi,c);}int base=w/Q*pref[Q];return memo[w]={base+lo,base+hi};};
 cout<<"Q="<<Q<<" phi="<<pref[Q]<<" limit="<<limit<<endl;
 for(int i=3;i<argc;i++){int w=stoi(argv[i]);auto [lo,hi]=range(w);int bad=0;for(int p:ps)if(p>last)bad+=range((w+p-1)/p).second;cout<<w<<" "<<lo<<" "<<hi<<" "<<bad<<" slack="<<lo-bad<<endl;}
}
