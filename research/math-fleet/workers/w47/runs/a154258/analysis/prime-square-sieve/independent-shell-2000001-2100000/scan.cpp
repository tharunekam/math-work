#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>
#include <fstream>
using namespace std; using u=uint64_t; using w=__uint128_t;
u powm(u a,u b,u n){u v=1;for(;b;b>>=1,a=(w)a*a%n)if(b&1)v=(w)v*a%n;return v;}
bool prime(u n){if(n<2)return false;for(u p:{2,3,5,7,11,13,17,19,23,29,31,37}){if(n==p)return true;if(n%p==0)return false;}u d=n-1,s=0;while(!(d&1))d>>=1,++s;for(u a:{2,3,5,7,11,13,17}){u x=powm(a,d,n);if(x==1||x==n-1)continue;bool ok=false;for(u r=1;r<s;r++){x=(w)x*x%n;if(x==n-1){ok=true;break;}}if(!ok)return false;}return true;}
int main(int argc,char**argv){assert(argc==4);u lo=stoull(argv[1]),hi=stoull(argv[2]);assert(lo>=3&&hi<10000000&&lo<=hi);u limit=(hi+1)*(hi+1);vector<u> f{0,1};while(f.back()<=limit)f.push_back(f.back()+f[f.size()-2]);map<u,pair<int,int>> shifts;for(int i=2;i<(int)f.size()&&f[i]<limit;i++)for(int j=2;j<(int)f.size()&&(w)f[j]*f[j]+f[i]<limit;j++)if((f[i]&1)||(f[j]&1))shifts.emplace(f[i]+f[j]*f[j],pair{i,j});vector<u> b;for(auto x:shifts)b.push_back(x.first);ofstream out(argv[3]);u roots=0,targets=0,distinct=0,maxdist=0,maxroot=0,maxoffset=0,maxprime=0,below=0,above=0,tests=0;for(u m=lo;m<=hi;++m){if(!prime(m))continue;++roots;u center=m*m;unordered_map<u,bool> cache;map<u,bool> used;for(u a:b){if(a>2*m)break;u n=center+a;auto it=lower_bound(b.begin(),b.end(),a);size_t l=it-b.begin(),r=l;u best=0,bestb=0;while(l>0||r<b.size()){bool left=l>0&&(r==b.size()||a-b[l-1]<=b[r]-a);u v=left?b[--l]:b[r++];if(v==a||((v^a)&1)||v+3>n)continue;u p=n-v;auto k=cache.find(p);bool ok;if(k==cache.end()){ok=prime(p);cache.emplace(p,ok);++tests;}else ok=k->second;if(ok){best=p;bestb=v;break;}}if(!best){cerr<<"FAIL "<<m<<" "<<a<<"\n";return 1;}++targets;used[best]=true;u dist=best>center?best-center:center-best;if(best<center)++below;else ++above;if(dist>maxdist){maxdist=dist;maxroot=m;maxoffset=a;maxprime=best;}auto [i,j]=shifts.at(a);auto [s,t]=shifts.at(bestb);out<<m<<' '<<i<<' '<<j<<' '<<best<<' '<<s<<' '<<t<<'\n';}distinct+=used.size();}cout<<"roots "<<roots<<" targets "<<targets<<" distinct_by_root "<<distinct<<" below "<<below<<" above "<<above<<" tested "<<tests<<" maxdist "<<maxdist<<" root "<<maxroot<<" shift "<<maxoffset<<" prime "<<maxprime<<"\n";}
