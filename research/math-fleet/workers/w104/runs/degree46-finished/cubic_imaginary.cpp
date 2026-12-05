#include <array>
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
U table[3][256];
U frob(U a){return table[0][a&255]^table[1][a>>8&255]^table[2][a>>16];}
V pack(U a,U b){return a|(V(b)<<m);}
V product(V x,V y){U a=x&mask,b=x>>m,c=y&mask,d=y>>m,ac=mul(a,c),bd=mul(b,d);return pack(ac^bd,mul(a^b,c^d)^ac);}
V power(V x,V k){V z=1;while(k){if(k&1)z=product(z,x);x=product(x,x);k>>=1;}return z;}
V value(U a,U b){U u=frob(a),v=frob(b),w=mul(b,b);return product(product(pack(a,b),pack(u^v,v)),pack(mul(a,a),w));}
V derivative(U a,U b){return value(a,b)^value(a^1,b);}
int main(){
 for(U block=0;block<3;block++)for(U i=1;i<256;i++){U k=__builtin_ctz(i),z=1u<<(8*block+k);if(z>=q)z=0;for(U j=0;j<11;j++)z=mul(z,z);table[block][i]=table[block][i&(i-1)]^z;}
 for(U target: {1u,2u,3u,7u}){
 std::unordered_map<U,std::array<V,2>> seen;
 for(U b=2;b<500000;b++){
  U pivot[23]{},pre[23]{};V start=derivative(0,b);std::vector<U> ker;
  auto red=[&](U x,U a){while(x){U i=31-__builtin_clz(x);if(!pivot[i])break;x^=pivot[i];a^=pre[i];}return std::pair<U,U>(x,a);};
  for(U i=0;i<23;i++){U e=1u<<i;auto [x,a]=red((derivative(e,b)^start)>>m,e);if(x){U p=31-__builtin_clz(x);pivot[p]=x;pre[p]=a;}else ker.push_back(a);}
  auto [r,base]=red((start>>m)^target,0);if(r||ker.size()>20)continue;
  std::vector<U> xs{base};for(U k:ker){U n=xs.size();for(U i=0;i<n;i++)xs.push_back(xs[i]^k);}
  for(U a:xs){if(a&1)continue;V y=derivative(a,b);if((y>>m)!=target)throw std::runtime_error("linear test");V raw=pack(a,b);auto &v=seen[y&mask];
   if(!v[0]){v[0]=raw;continue;}if(v[0]==raw)continue;if(!v[1]){v[1]=raw;continue;}if(v[1]==raw)continue;
   for(V p:{v[0],v[1],raw})if((power(p,16779265)^power(p^1,16779265))!=y)throw std::runtime_error("direct check");
   std::cout<<"s,r,d,status,output,x0,x1,x2,inputs_tested\n2051,2047,16779265,6,"<<y<<','<<v[0]<<','<<v[1]<<','<<raw<<','<<b<<'\n';return 0;
  }
 }}
 return 2;
}

