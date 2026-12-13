// Independent W39 g81 search: odd-prime bitmap, parity-separated targets,
// binary bit-sliced counters with saturation at four. Exact trial fallback.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using U=uint64_t;using W=__uint128_t;
int main(int argc,char**argv){
 assert(argc==4);const U lo=std::stoull(argv[1]),N=std::stoull(argv[2]),H=std::stoull(argv[3]),hi=lo+N-1;
 assert(N&&N%128==0&&lo>H+3&&hi<100000000000000000ULL);
 std::vector<U> f(2,1),c;f[0]=0;while(f.back()<=hi)f.push_back(f.back()+f[f.size()-2]);
 for(U t=1;;++t){W z=1;for(U j=1;j<=t;++j)z=z*(t+j)/j;c.push_back(z/(t+1));if(c.back()>hi)break;}
 std::map<U,std::pair<unsigned,unsigned>> shifts;
 for(unsigned t=1;t<=c.size();++t)for(unsigned s=2;s<f.size();++s)if(f[s]+c[t-1]+3<=hi)shifts.emplace(f[s]+c[t-1],std::make_pair(s,t));
 U R=0;while((R+1)*(R+1)<=hi)++R;std::vector<unsigned> lp(R+1),ps;
 for(unsigned i=2;i<=R;++i){if(!lp[i]){lp[i]=i;ps.push_back(i);}for(U p:ps){if(p>lp[i]||p*i>R)break;lp[p*i]=p;}}
 const U left=(lo-H)|1,M=(hi-left)/2+1;std::vector<U> prime((M+63)/64+2,~0ULL);
 for(U p:ps){if(p==2)continue;U v=left+(p-left%p)%p;if(!(v&1))v+=p;v=std::max(v,p*p);for(U j=(v-left)/2;j<M;j+=p)prime[j/64]&=~(1ULL<<(j%64));}
 U hist[5]={0,0,0,0,N},used=0,trial=0,low=0;struct Hit{U n;unsigned before,count;std::vector<U> more;};std::vector<Hit> hits;
 for(U parity=0;parity<2;++parity){const U start=lo+parity,K=N/2/64;std::vector<U> a(K),b(K),done(K);std::vector<uint32_t> active(K);for(U j=0;j<K;++j)active[j]=j;
  for(auto [h,st]:shifts){if(h>H)break;if(!((start-h)&1))continue;++used;U off=(start-h-left)/2,q=off/64,r=off%64;size_t k=0;
   for(U j:active){U x=prime[q+j]>>r;if(r)x|=prime[q+j+1]<<(64-r);x&=~done[j];U carry=a[j]&x;done[j]|=b[j]&carry;a[j]^=x;b[j]^=carry;if(done[j]!=~0ULL)active[k++]=j;}active.resize(k);
  }
  for(U j:active){U x=~done[j];while(x){unsigned k=__builtin_ctzll(x);U n=start+2*(64*j+k);unsigned before=((a[j]>>k)&1)+2*((b[j]>>k)&1);++hist[before];--hist[4];unsigned count=before;std::vector<U> more;
   for(auto [h,st]:shifts){if(h<=H)continue;if(h+3>n)break;U p=n-h;if(p%2==0)continue;bool good=true;for(U q:ps){if(q*q>p)break;++trial;if(p%q==0){good=false;break;}}if(good){assert(st.first>=2&&st.first<=n+1&&st.second>=1&&st.second<=n);more.push_back(p);if(++count==4)break;}}
   hits.push_back({n,before,count,more});if(count<4)++low;x&=x-1;}}
 }
 std::sort(hits.begin(),hits.end(),[](const Hit&x,const Hit&y){return x.n<y.n;});
 for(const auto&h:hits){std::cout<<"survivor "<<h.n<<" "<<h.before<<" "<<h.count;for(U p:h.more)std::cout<<" "<<p;std::cout<<"\n";}
 std::cout<<"summary "<<lo<<" "<<hi<<" "<<N<<" "<<H<<" "<<shifts.size()<<" "<<used<<" "<<ps.size();for(U v:hist)std::cout<<" "<<v;std::cout<<" "<<low<<" "<<trial<<"\n";
 return low?2:0;
}
