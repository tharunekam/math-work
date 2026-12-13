// W39 generation 82: exact six-distinct-prime threshold, independent odd-only segmented sieve.
// Strong witness to compositeness is used only for rejection; every survivor is tested by trial division.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using U=uint64_t;using W=__uint128_t;
U powmod(U a,U e,U p){U r=1;for(;e;e>>=1,a=W(a)*a%p)if(e&1)r=W(r)*a%p;return r;}
bool strong(U p){if(p==3)return true;U d=p-1;unsigned k=0;while(!(d&1)){d>>=1;++k;}U z=powmod(2,d,p);if(z==1||z==p-1)return true;for(unsigned i=1;i<k;++i){z=W(z)*z%p;if(z==p-1)return true;}return false;}
int main(int argc,char**argv){
 assert(argc==4);const U lo=std::stoull(argv[1]),N=std::stoull(argv[2]),H=std::stoull(argv[3]),hi=lo+N-1;
 assert(N&&N%128==0&&lo>H+3&&hi<100000000000000000ULL);
 std::vector<U> f{0,1},c;while(f.back()<=hi)f.push_back(f.back()+f[f.size()-2]);
 for(U t=1;;++t){W z=1;for(U j=1;j<=t;++j)z=z*(t+j)/j;c.push_back(z/(t+1));if(c.back()>hi)break;}
 std::map<U,std::pair<unsigned,unsigned>> shifts;
 for(unsigned t=1;t<=c.size();++t)for(unsigned s=2;s<f.size();++s)if(f[s]+c[t-1]+3<=hi)shifts.emplace(f[s]+c[t-1],std::make_pair(s,t));
 U R=0;while((R+1)*(R+1)<=hi)++R;std::vector<unsigned> lp(R+1),ps;
 for(unsigned i=2;i<=R;++i){if(!lp[i]){lp[i]=i;ps.push_back(i);}for(U p:ps){if(p>lp[i]||p*i>R)break;lp[p*i]=p;}}
 const U left=(lo-H)|1,M=(hi-left)/2+1;std::vector<U> prime((M+63)/64+2,~0ULL);
 for(U p:ps){if(p==2)continue;U v=left+(p-left%p)%p;if(!(v&1))v+=p;v=std::max(v,p*p);for(U j=(v-left)/2;j<M;j+=p)prime[j/64]&=~(1ULL<<(j%64));}
 U hist[7]={0,0,0,0,0,0,N},used=0,trial=0,witness=0,low=0;struct Hit{U n;unsigned before,count;std::vector<U> more;};std::vector<Hit> hits;
 for(U parity=0;parity<2;++parity){const U start=lo+parity,K=N/2/64;std::vector<U> a(K),b(K),c(K),done(K);std::vector<uint32_t> active(K);for(U j=0;j<K;++j)active[j]=j;
  for(auto [h,st]:shifts){if(h>H)break;if(!((start-h)&1))continue;++used;U off=(start-h-left)/2,q=off/64,r=off%64;size_t k=0;
   for(U j:active){U x=prime[q+j]>>r;if(r)x|=prime[q+j+1]<<(64-r);x&=~done[j];U ca=a[j]&x,cb=b[j]&ca;a[j]^=x;b[j]^=ca;c[j]^=cb;done[j]|=b[j]&c[j];if(done[j]!=~0ULL)active[k++]=j;}active.resize(k);
  }
  for(U j:active){U x=~done[j];while(x){unsigned k=__builtin_ctzll(x);U n=start+2*(64*j+k);unsigned before=((a[j]>>k)&1)+2*((b[j]>>k)&1)+4*((c[j]>>k)&1);assert(before<6);++hist[before];--hist[6];unsigned count=before;std::vector<U> more;
   for(auto [h,st]:shifts){if(h<=H)continue;if(h+3>n)break;U p=n-h;if(p%2==0)continue;if(!strong(p)){++witness;continue;}bool good=true;for(U q:ps){if(q*q>p)break;++trial;if(p%q==0){good=false;break;}}if(good){assert(st.first>=2&&st.first<=n+1&&st.second>=1&&st.second<=n);more.push_back(p);if(++count==6)break;}}
   hits.push_back({n,before,count,more});if(count<6)++low;x&=x-1;}}
 }
 std::sort(hits.begin(),hits.end(),[](const Hit&x,const Hit&y){return x.n<y.n;});
 for(const auto&h:hits){std::cout<<"survivor "<<h.n<<" "<<h.before<<" "<<h.count;for(U p:h.more)std::cout<<" "<<p;std::cout<<"\n";}
 std::cout<<"summary "<<lo<<" "<<hi<<" "<<N<<" "<<H<<" "<<shifts.size()<<" "<<used<<" "<<ps.size();for(U v:hist)std::cout<<" "<<v;std::cout<<" "<<low<<"\n";
 std::cerr<<"trial_divisions "<<trial<<" strong_composite_witnesses "<<witness<<"\n";
 return low?2:0;
}
