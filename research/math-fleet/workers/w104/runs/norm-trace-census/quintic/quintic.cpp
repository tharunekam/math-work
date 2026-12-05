// Original-field search for the inverse-ground odd-order shifts using the trace and norm of the derivative.
#include <wmmintrin.h>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <numeric>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <algorithm>
using U=uint64_t;
using Z=unsigned __int128;
unsigned g,n,j,q0,hdeg;
U mask,low;
U mul(U a,U b){
 auto p=_mm_clmulepi64_si128(_mm_cvtsi64_si128(a),_mm_cvtsi64_si128(b),0);
 U l=_mm_cvtsi128_si64(p),h=_mm_cvtsi128_si64(_mm_srli_si128(p,8));
 U t=(l>>n)|(h<<(64-n));
 auto u=_mm_clmulepi64_si128(_mm_cvtsi64_si128(t),_mm_cvtsi64_si128(low),0);
 U v=_mm_cvtsi128_si64(u);
 auto w=_mm_clmulepi64_si128(_mm_cvtsi64_si128(v>>n),_mm_cvtsi64_si128(low),0);
 return ((l^v)&mask)^_mm_cvtsi128_si64(w);
}
U sq(U a){return mul(a,a);}
U pw(U x,U k){U v=1;while(k){if(k&1)v=mul(v,x);x=sq(x);k>>=1;}return v;}
U inv(U x){if(!x)throw std::runtime_error("division by zero");return pw(x,mask-1);}
int top(U x){return 63-__builtin_clzll(x);}
struct Linear{
 U tab[6][256]{};
 template<class F>void set(F f){for(unsigned b=0;b<(n+7)/8;b++)for(unsigned i=1;i<256;i++){unsigned k=__builtin_ctz(i);U x=U(1)<<(8*b+k);tab[b][i]=tab[b][i&(i-1)]^(x<=mask?f(x):0);}}
 U operator()(U x)const{return tab[0][x&255]^tab[1][x>>8&255]^tab[2][x>>16&255]^tab[3][x>>24&255]^tab[4][x>>32&255];}
}fr,fr2,AS;
std::array<U,64> pivot{},pre{};
std::pair<U,U> reduce(U x,U a){for(int i=int(n)-1;i>=0;i--){if(((x>>i)&1)&&pivot[i]){x^=pivot[i];a^=pre[i];}}return {x,a};}
U trace(U x){U s=0;for(unsigned k=0;k<n;k++){s^=x;x=sq(x);}if(s>1)throw std::runtime_error("trace invariant");return s;}
std::vector<U> kfield;
U eta;
struct EL{U a,b;bool operator==(const EL&o)const{return a==o.a&&b==o.b;}};
EL add(EL x,EL y){return {x.a^y.a,x.b^y.b};}
EL lm(EL x,EL y){U bd=mul(x.b,y.b);return {mul(x.a,y.a)^mul(eta,bd),mul(x.a,y.b)^mul(x.b,y.a)^bd};}
EL lp(EL x,Z k){EL r{1,0};while(k){if(k&1)r=lm(r,x);x=lm(x,x);k>>=1;}return r;}
void emit(U r,U W,U C,U p2){
 U p=pw(p2,q0/2),z=0;bool found=false;for(U a:kfield)if((sq(a)^a)==(C^eta)){z=a;found=true;break;}if(!found)throw std::runtime_error("quadratic");
 U w=mul(p,W),t=mul(w,r),i=inv(w^t);
 EL Y{mul(p,z),p},x2{mul(i,Y.a^t),mul(i,Y.b)},x=lp(x2,Z(1)<<(2*n-1)),y=lp(Y,Z(1)<<(2*n-1));
 Z q=Z(1)<<n,d=q-1-(Z(1)<<(g*j));d+=(q-1)*(((q+2-d%(q+1))*(q/2))%(q+1));
 auto print=[](Z a){char buf[60];unsigned k=0;do{buf[k++]='0'+a%10;a/=10;}while(a);while(k)std::cout<<buf[--k];};
 std::vector<EL> points;
 for(unsigned i=0;i<hdeg;i++){points.push_back(x);points.push_back(add(x,{1,0}));x=lp(x,Z(q0)*q0);}
 for(unsigned i=0;i<points.size();i++){for(unsigned k=0;k<i;k++)if(points[i]==points[k])throw std::runtime_error("repeated");if(!(add(lp(points[i],d),lp(add(points[i],{1,0}),d))==y))throw std::runtime_error("derivative");}
 std::cout<<"{\"g\":"<<g<<",\"h\":"<<hdeg<<",\"j\":"<<j<<",\"base_modulus_low\":"<<low<<",\"eta\":"<<eta<<",\"r\":"<<r<<",\"W\":"<<W<<",\"C\":"<<C<<",\"exponent\":";print(d);std::cout<<",\"output\":";print((Z(y.b)<<n)|y.a);std::cout<<",\"points\":[";
 for(unsigned k=0;k<points.size();k++){if(k)std::cout<<",";print((Z(points[k].b)<<n)|points[k].a);}std::cout<<"]}\n";
}
struct Vec{U w,w2,l,z,z2;Vec operator^(const Vec &v)const{return {w^v.w,w2^v.w2,l^v.l,z^v.z,z2^v.z2};}};
U state;
U randomword(){U z=(state+=0x9e3779b97f4a7c15ULL);z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;return (z^(z>>31))&mask;}
int main(int argc,char**argv){if(argc!=5&&argc!=6)return 3;
 g=std::stoul(argv[1]);j=std::stoul(argv[2]);state=std::stoull(argv[3]);U limit=std::stoull(argv[4]);
 hdeg=argc==6?std::stoul(argv[5]):5;
 if((hdeg!=7&&hdeg!=5)||j==0||j>=hdeg||std::gcd(j,hdeg)!=1||g>8)return 3;
 n=hdeg*g;q0=1u<<g;
 switch(n){case 15:low=3;break;case 20:case 25:case 28:low=9;break;case 40:low=57;break;default:return 3;}
 mask=(U(1)<<n)-1;
 auto forward=[](U a){for(unsigned h=0;h<g*j;h++)a=sq(a);return a;};fr.set(forward);fr2.set([](U a){return fr(fr(a));});
 for(unsigned i=0;i<n;i++){U a=U(1)<<i;auto [v,c]=reduce(sq(a)^a,a);if(v){pivot[top(v)]=v;pre[top(v)]=c;}}
 AS.set([](U a){auto [v,c]=reduce(a,0);return c|(U(bool(v))<<n);});
 for(unsigned i=0;i<n;i++)for(unsigned t=0;t<=i;t++){
   U a=(U(1)<<i)^(U(1)<<t),v=AS(a),u=v&mask;
   if((v>>n)!=trace(a)||(!(v>>n)&&(sq(u)^u)!=a))throw std::runtime_error("linear section audit");
 }
 U gen=0;for(U a=2;!gen&&a<mask;a++){U b=pw(a,mask/(q0-1));std::vector<U> orbit;U x=1;do{orbit.push_back(x);x=mul(x,b);}while(x!=1&&orbit.size()<q0);if(orbit.size()==q0-1)gen=b;}
 kfield={0};U z=1,trMask=0;for(unsigned i=0;i<g;i++){if(trace(z)){trMask|=1u<<i;if(!eta)eta=z;}unsigned len=kfield.size();for(unsigned k=0;k<len;k++)kfield.push_back(kfield[k]^z);z=mul(z,gen);}
 if(!eta)throw std::runtime_error("eta");
 for(U it=0;it<limit;it++){U r=randomword();if(r<2||fr(r)==r)continue;U r1=fr(r),r2=fr(r1),u=r,numer=r,den=1;
 for(unsigned v=1;v<hdeg;v++){u=fr(u);if(v%2)den=mul(den,u);else numer=mul(numer,u);}
 U R=mul(numer,inv(den));if(mul(R,fr(R))!=sq(r))throw std::runtime_error("inverse Frobenius norm");
 U A=sq(r)^R,B=r^R;if(!A||!B||R==1)continue;
 U bA=mul(B,inv(A)),scale=mul(mul(A,1^R),inv(sq(B)));
 U K=mul(mul(mul(r^1,r1^1),mul(R^1,fr(R)^1)),inv(sq(r))),kRatio=mul(K,inv(fr(K)));
 auto make=[&](U w){U w1=fr(w),w2=fr(w1);return Vec{w,w2,mul(kRatio,sq(w1)),mul(r^1,w),mul(r2^1,w2)};};
 Vec basis[8];unsigned m2=0;
 for(unsigned i=0;i<g;i++){U a=AS(mul(scale,kfield[1u<<i]));m2|=unsigned(a>>n)<<i;basis[i]=make(mul(bA,a&mask));}
 Vec d=make(bA),v{},one{0,0,0,1,1};for(unsigned i=1;i<q0;i++){v=v^basis[__builtin_ctz(i)];unsigned c=i^(i>>1);if(!__builtin_parity(c&trMask)||__builtin_parity(c&m2))continue;
 for(unsigned h=0;h<2;h++){Vec u=(h?(v^d):v)^one;
 if(!u.w||!u.z||mul(u.l,u.z2)!=mul(mul(u.w,u.w2),u.z))continue;
 U p2=mul(mul(K,fr(u.w)),inv(mul(mul(u.w,u.z),fr(u.z))));if(!p2||p2!=fr(p2))throw std::runtime_error("candidate denominator");std::cerr<<"candidate at "<<it<<" r="<<r<<" W="<<u.w<<" C="<<kfield[c]<<" p2="<<p2<<"\n";if((mul(A,sq(u.w))^mul(B,u.w))!=mul(1^R,kfield[c]))throw std::runtime_error("quadratic root");emit(r,u.w,kfield[c],p2);std::cerr<<"r samples "<<it+1<<"\n";return 0;}
 }
 if((it&1048575)==1048575)std::cerr<<"r samples "<<it+1<<"\n";
 }
 return 2;
}
