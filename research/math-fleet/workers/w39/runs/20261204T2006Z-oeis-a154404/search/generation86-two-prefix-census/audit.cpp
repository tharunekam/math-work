#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>
using U=uint64_t;using W=__uint128_t;
// Exact full trial division, independent indexed-pair generator, no MR tests.
int main(int argc,char**argv){assert(argc>=2);for(int arg=1;arg<argc;++arg){U n=std::stoull(argv[arg]),root=std::sqrt((long double)n);while((root+1)*(root+1)<=n)++root;while(root*root>n)--root;std::vector<bool> mark(root+1);std::vector<U> primes;for(U d=2;d<=root;++d)if(!mark[d]){primes.push_back(d);if(d*d<=root)for(U j=d*d;j<=root;j+=d)mark[j]=true;}
std::vector<U> F{0,1};while(F.back()<n)F.push_back(F.back()+F[F.size()-2]);std::vector<U>C{1};for(U t=1;t<100;++t){W b=1;for(U i=1;i<=t;++i)b=b*(t+i)/i;W a=b/(t+1);if(a>=n)break;C.push_back(a);}U pairs=0,count=0,tests=0;std::cout<<"target "<<n<<'\n';for(U s=2;s<F.size();++s)for(U t=1;t<C.size();++t){if(F[s]+C[t]+3>n)continue;++pairs;U p=n-F[s]-C[t];if(p%2==0)continue;bool ok=true;for(U d:primes){if(d*d>p)break;++tests;if(p%d==0){ok=false;break;}}if(ok){++count;std::cout<<"witness "<<s<<' '<<t<<' '<<p<<'\n';}}std::cout<<"audit "<<n<<' '<<pairs<<' '<<count<<' '<<tests<<'\n';}}
