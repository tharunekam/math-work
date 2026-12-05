#include <array>
#include <algorithm>
#include <fstream>
#include <string>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <unordered_map>
#include <wmmintrin.h>
using U=std::uint32_t;
using V=std::uint64_t;
constexpr U m=23,q=U(1)<<m,mask=q-1;
U mul(U a,U b){
 V z=static_cast<V>(_mm_cvtsi128_si64(_mm_clmulepi64_si128(_mm_cvtsi64_si128(a),_mm_cvtsi64_si128(b),0)));
 V high=z>>m;z=(z&mask)^high^(high<<5);high=z>>m;return (z&mask)^high^(high<<5);
}
V pack(U a,U b){return a|(V(b)<<m);}
V product(V x,V y){U a=x&mask,b=x>>m,c=y&mask,d=y>>m,ac=mul(a,c),bd=mul(b,d);return pack(ac^bd,mul(a^b,c^d)^ac);}
V power(V x,V k){V z=1;while(k){if(k&1)z=product(z,x);x=product(x,x);k>>=1;}return z;}
constexpr V order=V(q)*q-1;
U tab[3][3][256]{};
unsigned bits[3]{};
V factors(unsigned i,U a,U b){
 const U* lo=tab[i][0];const U* mi=tab[i][1];const U* hi=tab[i][2];
 U x=lo[a&255]^mi[(a>>8)&255]^hi[a>>16];
 U y=lo[b&255]^mi[(b>>8)&255]^hi[b>>16];
 return pack(x^((bits[i]&1)?y:0),y);
}
void tables(V e){
 for(unsigned i=0;i<3;i++){bits[i]=__builtin_ctzll(e);e&=e-1;
  for(unsigned bl=0;bl<3;bl++)for(U v=1;v<256;v++){
   unsigned k=bl*8+__builtin_ctz(v);U z=k<m?(1u<<k):0;
   for(unsigned j=0;j<bits[i];j++)z=mul(z,z);
   tab[i][bl][v]=tab[i][bl][v&(v-1)]^z;
  }
 }
}
V derivative(U a,U b){
 V x=factors(0,a,b),y=factors(1,a,b),z=factors(2,a,b);
 return product(x,y)^product(x,z)^product(y,z)^x^y^z^1;
}
bool search(U s,U r,V d,V e,U limit){
 tables(e);
 for(U target:{1u,2u,3u,7u}){
  std::unordered_map<U,std::array<V,2>> seen;
  for(U b=2;b<limit;b++){
   U piv[m]{},pre[m]{};V first=derivative(0,b);std::vector<U> kernel;
   auto reduce=[&](U y,U a){while(y){unsigned k=31-__builtin_clz(y);if(!piv[k])break;y^=piv[k];a^=pre[k];}return std::pair<U,U>{y,a};};
   for(unsigned i=0;i<m;i++){U v=1u<<i;auto [y,a]=reduce((derivative(v,b)^first)>>m,v);
    if(y){U k=31-__builtin_clz(y);piv[k]=y;pre[k]=a;}else kernel.push_back(a);}
   auto [rem,base]=reduce((first>>m)^target,0);if(rem||kernel.size()>17)continue;
   std::vector<U> xs{base};for(U v:kernel){unsigned n=xs.size();for(unsigned i=0;i<n;i++)xs.push_back(xs[i]^v);}
   for(U aa:xs){if(aa&1)continue;V y=derivative(aa,b),x=pack(aa,b);
    if((y>>m)!=target)throw std::runtime_error("affine imaginary part");
    auto &hit=seen[y&mask];if(!hit[0]){hit[0]=x;continue;}if(hit[0]==x)continue;
    if(!hit[1]){hit[1]=x;continue;}if(hit[1]==x)continue;
    std::array<V,3> reps{hit[0],hit[1],x};
    for(V u:reps)if((power(u,e)^power(u^1,e))!=y)throw std::runtime_error("cubic derivative");
    V out=y;if(e!=d){V yi=power(y,order-1);for(V &z:reps)z=product(power(z,e),yi);out=power(yi,d);}
    std::vector<V> all;for(V u:reps){all.push_back(u);all.push_back(u^1);if((power(u,d)^power(u^1,d))!=out)throw std::runtime_error("original derivative");}
    std::sort(all.begin(),all.end());if(std::adjacent_find(all.begin(),all.end())!=all.end())throw std::runtime_error("duplicate points");
    std::cout<<s<<','<<r<<','<<d<<",6,"<<out<<','<<reps[0]<<','<<reps[1]<<','<<reps[2]<<','<<b<<'\n';
    return true;
   }
  }
 }
 return false;
}
int main(int argc,char**argv){
 if(argc!=3)return 3;std::ifstream input(argv[1]);if(!input)return 3;U limit=std::stoul(argv[2]);
 std::cout<<"s,r,d,status,output,x0,x1,x2,inputs_tested\n";
 U s,r;V d,e;while(input>>s>>r>>d>>e){if(__builtin_popcountll(e)!=3)return 4;search(s,r,d,e,limit);}
 return input.eof()?0:5;
}
