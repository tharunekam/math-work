#include <algorithm>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#include <set>
#include <string>
using namespace std;using U=uint64_t;
int main(int argc,char**argv){
 if(argc!=4)return 2;int H=stoi(argv[1]);U cap=stoull(argv[2]);ofstream out(argv[3]);U work=0,results=0;
 vector<int> sp(H+1);for(int p=2;p<=H;p++)if(sp[p]==0)for(int j=p;j<=H;j+=p)if(!sp[j])sp[j]=p;
 for(int h=2;h<=H;h++){
  vector<int> p;int e=h;bool sq=false;while(e>1){int q=sp[e];e/=q;if(e%q==0){sq=true;break;}p.push_back(q);}if(sq)continue;
  int s=p.size(),all=(1<<s)-1;vector<vector<U>> nums(all+1);vector<int> sz(all+1);nums[0]={1};
  for(int m=1;m<=all;m++){sz[m]=__builtin_popcount((unsigned)m);if(2*sz[m]>s)continue;int j=__builtin_ctz((unsigned)m);for(U x:nums[m^(1<<j)])while(x<=cap/p[j]){x*=p[j];nums[m].push_back(x);}}
  set<pair<U,U>> ab;
  for(int i=0;i<=all;i++)for(int j=i;j<=all;j++){if(i&j)continue;int rest=all^i^j;if(sz[rest]<max(sz[i],sz[j]))continue;
   auto covers=[&](U t){if(!t)return false;for(int z=0;z<s;z++)if(rest&(1<<z)){if(t%p[z])return false;do{t/=p[z];}while(t%p[z]==0);}return t==1;};
   for(U a:nums[i])for(U b:nums[j]){
    work++;if(a+b<=cap&&covers(a+b))ab.emplace(min(a,b),max(a,b));
    U x=min(a,b),y=max(a,b)-x;if(covers(y))ab.emplace(min(x,y),max(x,y));
   }
  }
  for(auto[a,b]:ab){out<<h<<' '<<a<<' '<<b<<'\n';results++;}
 }
 cerr<<"H="<<H<<" cap="<<cap<<" visits="<<work<<" abc="<<results<<"\n";
}