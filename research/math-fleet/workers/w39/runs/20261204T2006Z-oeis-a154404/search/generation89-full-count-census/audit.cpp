#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using U=uint64_t;using W=__uint128_t;
int main(int argc,char**argv){for(int i=1;i<argc;++i){U n=std::stoull(argv[i]),tests=0,pairs=0,odd=0,witnesses=0;std::vector<U> f{1,2};while(f.back()<=n)f.push_back(f.back()+f[f.size()-2]);W c=1;for(U t=1;c+4<=n;++t){for(U s=0;s<f.size()&&f[s]+c+3<=n;++s){++pairs;U p=n-f[s]-c;if(!(p&1))continue;++odd;bool prime=true;for(U d=3;d*d<=p;d+=2){++tests;if(p%d==0){prime=false;break;}}if(prime){++witnesses;std::cout<<"witness "<<n<<" "<<s+2<<" "<<t<<" "<<p<<"\n";}}c=c*(4*t+2)/(t+2);}std::cout<<"audit "<<n<<" "<<pairs<<" "<<odd<<" "<<tests<<" "<<witnesses<<"\n";}}
