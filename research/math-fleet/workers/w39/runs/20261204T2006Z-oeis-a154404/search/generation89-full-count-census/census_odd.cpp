#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
using U=uint64_t; using W=__uint128_t;
// Each indexed pair contributes one to the exact count, even for a repeated shift.
int main(int argc,char**argv){
 assert(argc==4); U lo=std::stoull(argv[1]),N=std::stoull(argv[2]),hi=lo+N-1;
 assert(N%128==0&&hi<341550071728321ULL);
 std::vector<U> f{0,1},c{1};while(f.back()<=hi)f.push_back(f.back()+f[f.size()-2]);for(U t=0;c.back()<=hi;++t)c.push_back(W(c.back())*(4*t+2)/(t+2));
 std::map<U,unsigned> weights;U pairs=0;for(U t=1;t<c.size();++t)for(U s=2;s<f.size();++s)if(f[s]+c[t]+3<=hi){++weights[f[s]+c[t]];++pairs;}
 assert(weights.rbegin()->first+3<=lo); // all translated intervals strictly positive, fixed pair set
 std::vector<std::pair<U,unsigned>> h(weights.begin(),weights.end());
 U root=std::sqrt((long double)hi);while((root+1)*(root+1)<=hi)++root;while(root*root>hi)--root;
 std::vector<unsigned> lp(root+1),ps;for(unsigned i=2;i<=root;++i){if(!lp[i]){lp[i]=i;ps.push_back(i);}for(U p:ps){if(p>lp[i]||p*i>root)break;lp[p*i]=p;}}
 std::vector<uint16_t> count(N); U clusters=0,span=0;
 for(size_t a=0;a<h.size();){size_t b=a;while(b+1<h.size()&&h[b+1].first-h[b].first<=N)++b;
 U L=(lo-h[b].first)|1,R=hi-h[a].first,M=(R-L)/2+1;assert(L>=3);++clusters;span+=R-L+1;
 std::vector<U> bits((M+63)/64+2,~U(0));for(U p:ps){if(p==2)continue;if(p*p>R)break;U v=L+(p-L%p)%p;if(!(v&1))v+=p;v=std::max(v,p*p);for(U j=(v-L)/2;j<M;j+=p)bits[j/64]&=~(U(1)<<(j%64));}
 for(size_t k=a;k<=b;++k){U s=h[k].first,start=lo+((lo-s)%2==0),off=(start-s-L)/2,q=off/64,r=off%64;
 for(U j=0;j<N/128;++j){U x=bits[q+j]>>r;if(r)x|=bits[q+j+1]<<(64-r);while(x){unsigned z=__builtin_ctzll(x);x&=x-1;count[start-lo+2*(64*j+z)]+=h[k].second;}}}a=b+1;}
 std::ofstream out(argv[3],std::ios::binary);out.write(reinterpret_cast<const char*>(count.data()),count.size()*sizeof(uint16_t));out.close();assert(out);
 std::map<unsigned,U> hist;U sum=0;for(auto x:count){++hist[x];sum+=x;}std::cout<<"summary "<<lo<<" "<<hi<<" "<<N<<" "<<pairs<<" "<<h.size()<<" "<<ps.size()<<" "<<clusters<<" "<<span<<" "<<sum<<"\n";for(auto [k,v]:hist)std::cout<<"hist "<<k<<" "<<v<<"\n";for(U i=0;i<N;++i)if(count[i]==hist.begin()->first)std::cout<<"minimum "<<lo+i<<" "<<count[i]<<"\n";
 return hist.begin()->first==0?3:0;
}
