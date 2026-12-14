#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
using U=uint64_t;using W=__uint128_t;
// Independent Catalan binomials, ordinary Eratosthenes, sorted prime-offset scatter.
int main(int argc,char**argv){
 assert(argc==4);U lo=std::stoull(argv[1]),N=std::stoull(argv[2]),hi=lo+N-1;assert(hi<341550071728321ULL);
 std::vector<U> f{1,2},c;while(f.back()<=hi)f.push_back(f.back()+f[f.size()-2]);for(U t=1;;++t){W b=1;for(U i=1;i<=t;++i)b=b*(t+i)/i;U v=b/(t+1);if(v>hi)break;c.push_back(v);}
 std::vector<U> h;for(U a:f)for(U b:c)if(a+b+3<=hi)h.push_back(a+b);std::sort(h.begin(),h.end());assert(h.back()+3<=lo);U distinct=1;for(size_t i=1;i<h.size();++i)distinct+=h[i]!=h[i-1];
 U root=std::sqrt((long double)hi);while((root+1)*(root+1)<=hi)++root;while(root*root>hi)--root;
 std::vector<uint8_t> base(root+1,1);base[0]=base[1]=0;for(U p=2;p*p<=root;++p)if(base[p])for(U j=p*p;j<=root;j+=p)base[j]=0;std::vector<U> ps;for(U p=2;p<=root;++p)if(base[p])ps.push_back(p);
 std::vector<uint16_t> count(N);U clusters=0,span=0;
 // Different cluster policy: permit one interval length of gap between blocks.
 for(size_t a=0;a<h.size();){size_t b=a;while(b+1<h.size()&&h[b+1]-h[b]<=2*N)++b;U L=lo-h[b],R=hi-h[a],M=R-L+1;assert(L>=3&&M<UINT32_MAX);++clusters;span+=M;
 std::vector<uint8_t> seg(M,1);for(U p:ps){if(p*p>R)break;U v=std::max(p*p,L+(p-L%p)%p);for(U j=v-L;j<M;j+=p)seg[j]=0;}
 std::vector<uint32_t> offsets;for(U j=0;j<M;++j)if(seg[j])offsets.push_back(j);
 for(size_t k=a;k<=b;++k){U low=lo-h[k]-L,high=low+N;auto i=std::lower_bound(offsets.begin(),offsets.end(),low),e=std::lower_bound(i,offsets.end(),high);for(;i!=e;++i)++count[*i-low];}a=b+1;}
 std::ofstream out(argv[3],std::ios::binary);out.write(reinterpret_cast<const char*>(count.data()),count.size()*sizeof(uint16_t));out.close();assert(out);
 std::map<unsigned,U> hist;U sum=0;for(auto x:count){++hist[x];sum+=x;}std::cout<<"summary "<<lo<<" "<<hi<<" "<<N<<" "<<h.size()<<" "<<distinct<<" "<<ps.size()<<" "<<clusters<<" "<<span<<" "<<sum<<"\n";for(auto [k,v]:hist)std::cout<<"hist "<<k<<" "<<v<<"\n";for(U i=0;i<N;++i)if(count[i]==hist.begin()->first)std::cout<<"minimum "<<lo+i<<" "<<count[i]<<"\n";
 return hist.begin()->first==0?3:0;
}
