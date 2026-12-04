// Bounded degree-41 witness search for the fixed split derivative cover.
// GF(2^41)[W]/(W^2+W+1), base polynomial X^41+X^3+1.
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <algorithm>
#include <wmmintrin.h>
using u64=uint64_t;
using u128=__uint128_t;
const u64 q=1ULL<<41,mask=q-1;
u64 bm(u64 a,u64 b){
 __m128i z=_mm_clmulepi64_si128(_mm_set_epi64x(0,a),_mm_set_epi64x(0,b),0);
 alignas(16) u64 lo[2];_mm_store_si128((__m128i*)lo,z);
 u128 p=((u128)lo[1]<<64)|lo[0],h=p>>41;
 p=(p&mask)^h^(h<<3);h=p>>41;return (u64)((p&mask)^h^(h<<3));
}
struct E{u64 a=0,b=0;bool operator==(E v)const{return a==v.a&&b==v.b;}
 bool operator!=(E v)const{return !(*this==v);}
 E operator+(E v)const{return {a^v.a,b^v.b};}
 E operator*(E v)const{u64 h=bm(b,v.b),g=bm(a,v.a);return {g^h,bm(a^b,v.a^v.b)^g};}
 E sq()const{return (*this)*(*this);} E cq()const{return {a^b,b};}
 E pw(u128 n)const{E z{1},x=*this;while(n){if(n&1)z=z*x;n>>=1;x=x.sq();}return z;}
 E inv()const{assert(*this!=E{});return pw(((u128)q*q)-2);}
};
using P=std::vector<E>;
const P X{{0},{1}},one{{1}};
void trim(P&f){while(!f.empty()&&f.back()==E{})f.pop_back();}
P add(P f,const P&g){f.resize(std::max(f.size(),g.size()));for(size_t i=0;i<g.size();++i)f[i]=f[i]+g[i];trim(f);return f;}
P mul(const P&f,const P&g){if(f.empty()||g.empty())return {};P o(f.size()+g.size()-1);for(size_t i=0;i<f.size();++i)
 for(size_t j=0;j<g.size();++j)o[i+j]=o[i+j]+f[i]*g[j];trim(o);return o;}
P sq(const P&f){if(f.empty())return {};P z(2*f.size()-1);for(size_t i=0;i<f.size();++i)z[2*i]=f[i].sq();return z;}
P cu(const P&f){return mul(f,sq(f));}
P mon(P f){if(f.empty())return {};E a=f.back().inv();for(E&c:f)c=c*a;return f;}
P rem(P f,const P&g){assert(g.size()&&g.back()==E{1});while(f.size()>=g.size()){
 size_t n=f.size()-g.size();E a=f.back();for(size_t i=0;i<g.size();++i)f[n+i]=f[n+i]+a*g[i];trim(f);}return f;}
P gcd(P a,P b){while(!b.empty()){b=mon(b);a=rem(a,b);std::swap(a,b);}return mon(a);}
P der(const P&f){P z(f.size());for(size_t i=1;i<f.size();i+=2)z[i-1]=f[i];trim(z);return z;}
E ev(const P&f,E v){E z{};for(size_t i=f.size();i--;)z=z*v+f[i];return z;}
void roots(P f,std::vector<E>&out){if(f.size()==2){out.push_back(f[0]);return;}
 for(int i=0;i<82;++i){E a=i<41?E{1ULL<<i,0}:E{0,1ULL<<(i-41)};P h=mul({a},X),tr{};
  for(int j=0;j<82;++j){tr=add(tr,h);h=rem(sq(h),f);}
  P g=gcd(f,tr);
  if(g.size()>1&&g.size()<f.size()){
    P g1=gcd(f,add(tr,one));assert(g.size()+g1.size()==f.size()+1);
    roots(g,out);roots(g1,out);return;}}
 assert(false);
}
u64 state=0xc125dfa8b3ef9a77ULL;u64 rng(){state^=state<<13;state^=state>>7;state^=state<<17;return state;}
int main(){
 E omega{0,1};assert(omega.sq()+omega==E{1});assert(omega.pw(q)==omega.cq());
 P p=add(sq(X),X),D=add(p,one);
 for(int trial=0;trial<512;++trial){E b{rng()&mask,rng()&mask};if(!b.b)continue;
  P N=add(mul({b},cu(p)),cu(X)),P0=mul(N,add(N,D));
  P F=mon(add(add(mul({b.cq()},cu(P0)),cu(mul(N,D))),mul(mul(X,sq(sq(D))),add(P0,sq(D)))));
  assert(F.size()==37);if(gcd(F,der(F))!=one)continue;
  P H=X;for(int j=0;j<41;++j)H=rem(sq(H),F);
  P lin=gcd(F,add(mul(D,H),N));if(lin.size()<9)continue;
  std::vector<E> xs;roots(lin,xs);std::sort(xs.begin(),xs.end(),[](E a,E b){return a.b<b.b||(a.b==b.b&&a.a<b.a);});
  std::vector<E> good;for(E x:xs)if(x!=E{}&&x!=E{1}){
    assert(ev(F,x)==E{}&&ev(D,x)!=E{}&&x.cq()*ev(D,x)==ev(N,x));
    assert((x+E{1}).pw(q-3)+x.pw(q-3)==b);good.push_back(x);}
  assert(good.size()>=6);printf("m=41 q=%llu base_modulus=0x20000000009 tower=W^2+W+1 seed=0xc125dfa8b3ef9a77 attempts=%d\n",(unsigned long long)q,trial+1);
  printf("b=%llu,%llu split_eliminant_degree=36 derivative_gcd=1 descended_root_count=%zu actual_fiber_count=%zu\n",(unsigned long long)b.a,(unsigned long long)b.b,xs.size(),good.size());
  for(E x:good)printf("input=%llu,%llu output=%llu,%llu\n",(unsigned long long)x.a,(unsigned long long)x.b,(unsigned long long)b.a,(unsigned long long)b.b);
  return 0;}
 return 2;
}
