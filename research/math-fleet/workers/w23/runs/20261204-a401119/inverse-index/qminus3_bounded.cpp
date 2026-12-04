// Bounded odd-degree witnesses for x^(q-3) at increment 1.
// GF(2^m)[W]/(W^2+W+eta), input-supplied base modulus and verified trace-one eta.
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <algorithm>
#include <wmmintrin.h>
using u64=uint64_t;
using u128=__uint128_t;

int m;u64 tail;u128 q,mask,eta;
u128 cl(u64 a,u64 b){__m128i v=_mm_clmulepi64_si128(_mm_set_epi64x(0,a),_mm_set_epi64x(0,b),0);
 alignas(16) u64 w[2];_mm_store_si128((__m128i*)w,v);return ((u128)w[1]<<64)|w[0];}
u128 bm(u128 a,u128 b){u128 t=cl((u64)a,(u64)b),u=cl(a>>64,b>>64),v=cl((u64)a^(u64)(a>>64),(u64)b^(u64)(b>>64))^t^u;
 u128 l=t^(v<<64),r=u^(v>>64),h=(l>>m)^(r<<(128-m));
 u128 n=(l&mask)^cl((u64)h,tail)^(cl(h>>64,tail)<<64);
 while(n>>m)n=(n&mask)^cl((u64)(n>>m),tail);return n;}
u128 bpower(u128 a,u128 e){u128 z=1;while(e){if(e&1)z=bm(z,a);a=bm(a,a);e>>=1;}return z;}
u128 trace(u128 a){u128 z=0;for(int i=0;i<m;++i){z^=a;a=bm(a,a);}return z;}
struct E{u128 a=0,b=0;
 bool operator==(E v)const{return a==v.a&&b==v.b;}bool operator!=(E v)const{return !(*this==v);}
 E operator+(E v)const{return {a^v.a,b^v.b};}
 E operator*(E v)const{u128 h=bm(b,v.b),g=bm(a,v.a);return {g^(eta==1?h:bm(eta,h)),bm(a^b,v.a^v.b)^g};}
 E sq()const{return (*this)*(*this);}E cq()const{return {a^b,b};}
 E pw(u128 k)const{E z{1},x=*this;while(k){if(k&1)z=z*x;x=x.sq();k>>=1;}return z;}
 E inv()const{E t=(*this)*cq();assert(t.a&&t.b==0);u128 v=bpower(t.a,q-2);return {bm(v,a^b),bm(v,b)};}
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
 for(int i=0;i<2*m;++i){E a=i<m?E{(u128)1<<i,0}:E{0,(u128)1<<(i-m)};P h=mul({a},X),tr{};
  for(int j=0;j<2*m;++j){tr=add(tr,h);h=rem(sq(h),f);}
  P g=gcd(f,tr);
  if(g.size()>1&&g.size()<f.size()){
    P g1=gcd(f,add(tr,one));assert(g.size()+g1.size()==f.size()+1);
    roots(g,out);roots(g1,out);return;}}
 assert(false);
}
u64 state=0xc125dfa8b3ef9a77ULL;u64 rng(){state^=state<<13;state^=state>>7;state^=state<<17;return state;}

#include <cstdlib>
#include <cstring>
u128 random_element(){u64 a=rng(),b=rng();return (a^((u128)b<<64))&mask;}
void number(u128 v){if(v>>64)printf("%llx%016llx",(unsigned long long)(v>>64),(unsigned long long)v);else printf("%llx",(unsigned long long)v);}
void coord(E x){number(x.a);putchar(',');number(x.b);}
int main(int argc,char**argv){assert(argc==3);m=atoi(argv[1]);tail=strtoull(argv[2],nullptr,0);
 assert(7<=m&&m<=99&&tail<65536);q=(u128)1<<m;mask=q-1;
 eta=1;while(trace(eta)!=1)eta<<=1;assert(eta<q);E W{0,1};assert(W.sq()+W==E{eta});assert(W.pw(q)==W.cq());
 P p=add(sq(X),X),D=add(p,one);
 for(int trial=0;trial<256;++trial){E x0{random_element(),random_element()};E b=x0.pw(q-3)+(x0+E{1}).pw(q-3);if(!b.b)continue;
  P N=add(mul({b},cu(p)),cu(X)),P0=mul(N,add(N,D));
  P F=mon(add(add(mul({b.cq()},cu(P0)),cu(mul(N,D))),mul(mul(X,sq(sq(D))),add(P0,sq(D)))));
  assert(F.size()==37);if(gcd(F,der(F))!=one)continue;
  P H=X;for(int j=0;j<m;++j)H=rem(sq(H),F);
  P lin=gcd(F,add(mul(D,H),N));if(lin.size()<9)continue;
  std::vector<E> xs;roots(lin,xs);std::sort(xs.begin(),xs.end(),[](E a,E b){return a.b<b.b||(a.b==b.b&&a.a<b.a);});
  std::vector<E> good;for(E x:xs)if(x!=E{}&&x!=E{1}){
    assert(ev(F,x)==E{}&&ev(D,x)!=E{}&&x.cq()*ev(D,x)==ev(N,x));
    assert((x+E{1}).pw(q-3)+x.pw(q-3)==b);good.push_back(x);}
  
assert(good.size()>=6);printf("%d %llu ",m,(unsigned long long)tail);number(eta);printf(" %d ",trial+1);coord(b);
 for(E x:good){putchar(' ');coord(x);}putchar(10);return 0;}return 2;}
