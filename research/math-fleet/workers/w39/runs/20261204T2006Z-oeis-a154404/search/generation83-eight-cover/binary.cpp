// W39 generation 83. Adapted from generation82 cover_odd.cpp (blob 3e5e7e879a7d71357d7fc5762f60a3e634ff6727).
// Binary bit-sliced counters saturate at eight. Exact fallback: first seven prime bases,
// Jiang-Deng, Math. Comp. 83 (2014), 2915-2924: odd p < 341550071728321.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using U=uint64_t; using W=__uint128_t;
constexpr unsigned K=8;
U power(U a,U e,U n){U z=1;for(;e;e>>=1,a=W(a)*a%n)if(e&1)z=W(z)*a%n;return z;}
bool isprime(U n){assert(n<341550071728321ULL);if(n<2)return false;for(U a:{2,3,5,7,11,13,17}){if(n==a)return true;if(n%a==0)return false;}U d=n-1;unsigned s=0;while(!(d&1)){d>>=1;++s;}for(U a:{2,3,5,7,11,13,17}){U x=power(a,d,n);if(x==1||x==n-1)continue;bool pass=false;for(unsigned r=1;r<s;++r){x=W(x)*x%n;if(x==n-1){pass=true;break;}}if(!pass)return false;}return true;}
int main(int argc,char**argv){
 assert(argc==4); const U lo=std::stoull(argv[1]),N=std::stoull(argv[2]),H=std::stoull(argv[3]),hi=lo+N-1;
 assert(N&&N%128==0&&lo>H+3&&hi<341550071728321ULL);
 std::vector<U> f{0,1},c;while(f.back()<=hi)f.push_back(f.back()+f[f.size()-2]);
 for(U t=1;;++t){W z=1;for(U j=1;j<=t;++j)z=z*(t+j)/j;c.push_back(z/(t+1));if(c.back()>hi)break;}
 std::map<U,std::pair<unsigned,unsigned>> shifts;
 for(unsigned t=1;t<=c.size();++t)for(unsigned s=2;s<f.size();++s)if(f[s]+c[t-1]+3<=hi)shifts.emplace(f[s]+c[t-1],std::make_pair(s,t));
 U R=0;while((R+1)*(R+1)<=hi)++R;std::vector<unsigned> lp(R+1),ps;
 for(unsigned i=2;i<=R;++i){if(!lp[i]){lp[i]=i;ps.push_back(i);}for(U p:ps){if(p>lp[i]||p*i>R)break;lp[p*i]=p;}}
 const U left=(lo-H)|1,M=(hi-left)/2+1;std::vector<U> prime((M+63)/64+2,~0ULL);
 for(U p:ps){if(p==2)continue;U v=left+(p-left%p)%p;if(!(v&1))v+=p;v=std::max(v,p*p);for(U j=(v-left)/2;j<M;j+=p)prime[j/64]&=~(1ULL<<(j%64));}
 U hist[K+1]={},used=0,tests=0,low=0,zero=0;hist[K]=N; struct Hit{U n;unsigned before,count;std::vector<U> more;};std::vector<Hit> hits;
 for(U parity=0;parity<2;++parity){const U start=lo+parity,L=N/2/64;std::vector<U> a(L),b(L),c2(L),d(L),done(L);std::vector<uint32_t> active(L);for(U j=0;j<L;++j)active[j]=j;
  for(auto [h,st]:shifts){if(h>H)break;if(!((start-h)&1))continue;++used;U off=(start-h-left)/2,q=off/64,r=off%64;size_t k=0;
   for(U j:active){U x=prime[q+j]>>r;if(r)x|=prime[q+j+1]<<(64-r);x&=~done[j];U ca=a[j]&x,cb=b[j]&ca,cc=c2[j]&cb;a[j]^=x;b[j]^=ca;c2[j]^=cb;d[j]^=cc;done[j]|=d[j];if(done[j]!=~0ULL)active[k++]=j;}active.resize(k);
  }
  for(U j:active){U x=~done[j];while(x){unsigned k=__builtin_ctzll(x);U n=start+2*(64*j+k);unsigned before=((a[j]>>k)&1)+2*((b[j]>>k)&1)+4*((c2[j]>>k)&1)+8*((d[j]>>k)&1);assert(before<K);++hist[before];--hist[K];unsigned count=before;std::vector<U> more;
   for(auto [h,st]:shifts){if(h<=H)continue;if(h+3>n)break;U p=n-h;if(p%2==0)continue;++tests;if(isprime(p)){assert(st.first>=2&&st.first<=n+1&&st.second>=1&&st.second<=n);more.push_back(p);if(++count==K)break;}}
   hits.push_back({n,before,count,more});if(count<K)++low;if(!count)++zero;x&=x-1;}}
 }
 std::sort(hits.begin(),hits.end(),[](const Hit&x,const Hit&y){return x.n<y.n;});
 for(const auto&h:hits){std::cout<<"survivor "<<h.n<<" "<<h.before<<" "<<h.count;for(U p:h.more)std::cout<<" "<<p;std::cout<<"\n";}
 std::cout<<"summary "<<lo<<" "<<hi<<" "<<N<<" "<<H<<" "<<shifts.size()<<" "<<used<<" "<<ps.size();for(U v:hist)std::cout<<" "<<v;std::cout<<" "<<low<<" "<<zero<<"\n";
 std::cerr<<"fallback_tests "<<tests<<"\n";
 return zero?3:0;
}
