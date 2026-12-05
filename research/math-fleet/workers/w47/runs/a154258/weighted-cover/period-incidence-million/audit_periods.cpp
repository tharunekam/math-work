#include <cstdint>
#include <iostream>
#include <vector>
#include <string>
using namespace std;
using u64=uint64_t;
struct M{u64 a,b,c,d;};
M mul(M x,M y,u64 p){return {(x.a*y.a+x.b*y.c)%p,(x.a*y.b+x.b*y.d)%p,(x.c*y.a+x.d*y.c)%p,(x.c*y.b+x.d*y.d)%p};}
bool identity(u64 n,u64 p){M x{1,1,1,0},y{1,0,0,1};for(;n;n>>=1){if(n&1)y=mul(y,x,p);x=mul(x,x,p);}return y.a==1&&y.b==0&&y.c==0&&y.d==1;}
int main(int argc,char**argv){if(argc!=2)return 2;unsigned B=stoul(argv[1]);if(B>1000000)return 2;vector<bool> prime(B+1,true);prime[0]=prime[1]=false;for(unsigned p=2;p<=B/p;++p)if(prime[p])for(unsigned i=p*p;i<=B;i+=p)prime[i]=false;unsigned count=0;for(unsigned p=3;p<=B;p+=2)if(prime[p]){u64 P,T;if(!(cin>>P>>T)||P!=p||T==0||!identity(T,p))return 1;u64 n=T;for(u64 q=2;q<=n/q;++q)if(n%q==0){if(identity(T/q,p))return 1;while(n%q==0)n/=q;}if(n>1&&identity(T/n,p))return 1;++count;}u64 extra;if(cin>>extra)return 1;cout<<"verified "<<count<<" minimal full-state periods by independent matrix exponentiation\n";}
