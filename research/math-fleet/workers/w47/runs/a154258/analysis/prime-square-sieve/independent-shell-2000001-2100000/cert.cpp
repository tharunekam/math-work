#include <cstdint>
#include <cassert>
#include <iostream>
#include <fstream>
#include <unordered_set>
#include <vector>
#include <map>
#include <algorithm>
#include <numeric>
using namespace std;using u=uint64_t;using w=__uint128_t;
u mul(u a,u b,u n){return (w)a*b%n;}
u powm(u a,u b,u n){u v=1;for(;b;b>>=1,a=mul(a,a,n))if(b&1)v=mul(v,a,n);return v;}
bool mr(u n){if(n<2)return false;for(u p:{2,3,5,7,11,13,17,19,23,29,31,37}){if(n==p)return true;if(n%p==0)return false;}u d=n-1,s=0;while(!(d&1))d>>=1,++s;for(u a:{2,3,5,7,11,13,17}){u x=powm(a,d,n);if(x==1||x==n-1)continue;bool ok=false;for(u r=1;r<s;r++){x=mul(x,x,n);if(x==n-1){ok=true;break;}}if(!ok)return false;}return true;}
u rho(u n){for(u c=1;;++c){u x=2,y=2,g=1;auto f=[&](u x){return (mul(x,x,n)+c)%n;};for(int i=0;g==1&&i<500000;++i){x=f(x);y=f(f(y));g=gcd(x>y?x-y:y-x,n);}if(g>1&&g<n)return g;}}
void factor(u n,map<u,int>& out){if(n==1)return;for(u p:{2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97})while(n%p==0){++out[p];n/=p;}if(n==1)return;if(mr(n)){++out[n];return;}u d=rho(n);factor(d,out);factor(n/d,out);}
int main(int argc,char**argv){assert(argc==3);ifstream in(argv[1]);ofstream out(argv[2]);unordered_set<u> done{2};u m,p,i,j,s,t;u count=0;auto certify=[&](auto&& self,u n)->void{if(done.count(n))return;assert(n>2);map<u,int> fs;factor(n-1,fs);for(auto [q,e]:fs)self(self,q);u a=2;for(;a<n;++a){if(powm(a,n-1,n)!=1)continue;bool ok=true;for(auto [q,e]:fs){u v=powm(a,(n-1)/q,n);if(gcd((v+n-1)%n,n)!=1){ok=false;break;}}if(ok)break;}assert(a<n);out<<n<<' '<<a<<' '<<fs.size();for(auto [q,e]:fs)out<<' '<<q<<' '<<e;out<<'\n';done.insert(n);++count;};while(in>>m>>i>>j>>p>>s>>t){certify(certify,m);certify(certify,p);}assert(in.eof());cout<<"Lucas nodes "<<count<<" including recursive factors; base prime 2 separate\n";}
