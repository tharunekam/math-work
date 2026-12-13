// Complete indexed residual classification for all zero-prefix candidates.
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using U=uint64_t;using W=__uint128_t;
int main(){
 U n;while(std::cin>>n){assert(n>4&&n<100000000000000000ULL);std::vector<U> f{0,1},c{1};while(f.back()<=n)f.push_back(f.back()+f[f.size()-2]);for(U t=0;c.back()<=n;++t)c.push_back(W(c.back())*(4*t+2)/(t+2));
 U R=0;while((R+1)*(R+1)<=n)++R;std::vector<bool> a(R+1);std::vector<U> ps;for(U p=2;p<=R;++p)if(!a[p]){ps.push_back(p);if(p*p<=R)for(U j=p*p;j<=R;j+=p)a[j]=true;}
 U pairs=0,good=0;for(unsigned s=2;s<f.size();++s)for(unsigned t=1;t<c.size();++t){if(f[s]+c[t]+3>n)continue;U p=n-f[s]-c[t],d=0;for(U q:ps){if(q*q>p)break;if(p%q==0){d=q;break;}}if(!d&&p%2)++good;++pairs;std::cout<<n<<' '<<s<<' '<<t<<' '<<p<<' '<<d<<'\n';}std::cerr<<n<<' '<<pairs<<' '<<good<<'\n';
 }
}
