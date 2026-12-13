// W39 g80: exact contiguous positivity with compact index-pair certificates.
// Registered indices s>=2, t>=1; certificate code is 256*s+t, LE uint16.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <tuple>
#include <vector>
using U=uint64_t; using W=__uint128_t;
int main(int argc,char** argv){
 assert(argc==4); U lo=std::stoull(argv[1]), N=std::stoull(argv[2]), hi=lo+N-1;
 const U H=1000000; assert(lo>H+3 && N && N<=16777216 && hi<100000000000000000ULL);
 std::vector<U> f{0,1},c{1}; while(f.back()<=hi)f.push_back(f.back()+f[f.size()-2]);
 for(U t=0;c.back()<=hi;++t)c.push_back(W(c.back())*(4*t+2)/(t+2));
 std::vector<std::tuple<U,unsigned,unsigned>> shifts;
 for(unsigned s=2;s<f.size();++s)for(unsigned t=1;t<c.size();++t)if(f[s]+c[t]+3<=hi)shifts.emplace_back(f[s]+c[t],s,t);
 std::sort(shifts.begin(),shifts.end()); shifts.erase(std::unique(shifts.begin(),shifts.end(),[](auto a,auto b){return std::get<0>(a)==std::get<0>(b);}),shifts.end());
 U lim=0;while((lim+1)*(lim+1)<=hi)++lim;
 std::vector<bool> base(lim+1);std::vector<U> primes;
 for(U i=2;i<=lim;++i)if(!base[i]){primes.push_back(i);if(i*i<=lim)for(U j=i*i;j<=lim;j+=i)base[j]=true;}
 U origin=lo-H, M=N+H; std::vector<U> bits((M+63)/64+2,0xaaaaaaaaaaaaaaaaULL);
 // Set exactly the odd candidates in the residual interval.
 if(origin&1)for(auto &x:bits)x=0x5555555555555555ULL;
 for(U p:primes)if(p!=2){U a=std::max(p*p,origin+(p-origin%p)%p);if(!(a&1))a+=p;for(U j=a-origin;j<M;j+=2*p)bits[j/64]&=~(1ULL<<(j%64));}
 std::vector<U> uncovered((N+63)/64,~0ULL);if(N%64)uncovered.back()=(1ULL<<(N%64))-1;
 std::vector<uint16_t> out(N);U missing=N,small=0,trial=0;
 for(auto [h,s,t]:shifts){if(h>H||!missing)break;assert(s<256&&t<256);U off=H-h, q=off/64, b=off%64;
  for(U j=0;j<uncovered.size();++j){if(!uncovered[j])continue;U x=bits[q+j]>>b;if(b)x|=bits[q+j+1]<<(64-b);x&=uncovered[j];uncovered[j]^=x;
   while(x){unsigned z=__builtin_ctzll(x);out[j*64+z]=256*s+t;--missing;++small;x&=x-1;}}
 }
 // No witness is assumed for a survivor: classify residuals by full trial division.
 for(U i=0;i<N;++i)if(!out[i]){U n=lo+i;for(auto [h,s,t]:shifts){if(h+3>n)break;if(h<=H)continue;U p=n-h;if(!(p&1))continue;bool good=true;for(U q:primes){if(q*q>p)break;++trial;if(p%q==0){good=false;break;}}if(good){out[i]=256*s+t;--missing;break;}}if(!out[i]){std::cerr<<"UNREPRESENTED "<<n<<"\n";return 2;}}
 assert(!missing);FILE*fp=fopen(argv[3],"wb");assert(fp); // explicitly little endian
 std::vector<unsigned char> buf(2*N);for(U i=0;i<N;++i){buf[2*i]=out[i]&255;buf[2*i+1]=out[i]>>8;}
 assert(fwrite(buf.data(),1,buf.size(),fp)==buf.size());assert(fclose(fp)==0);
 std::cout<<"witness "<<lo<<" "<<hi<<" "<<N<<" small "<<small<<" fallback "<<N-small<<" trial "<<trial<<" bytes "<<buf.size()<<"\n";
}
