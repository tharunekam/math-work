#include <gmpxx.h>
#include <iostream>
#include <stdexcept>

using Z=mpz_class;

Z mod(const Z& x,const Z& n) { Z a; mpz_mod(a.get_mpz_t(),x.get_mpz_t(),n.get_mpz_t()); return a; }
Z power(Z x,unsigned e) { Z a; mpz_pow_ui(a.get_mpz_t(),x.get_mpz_t(),e); return a; }
Z scalar(const Z& t,const Z& exponent,const Z& n) {
    Z x=2,y=t;
    for(size_t i=mpz_sizeinbase(exponent.get_mpz_t(),2);i-- >0;) {
        const Z cross=mod(x*y-t,n);
        if(mpz_tstbit(exponent.get_mpz_t(),i)){ x=cross;y=mod(y*y-2,n); }
        else {y=cross;x=mod(x*x-2,n);}
    }
    return x;
}
Z quadratic(const Z& t,const Z& exponent,const Z& n) {
    Z a=0,b=1;
    for(size_t i=mpz_sizeinbase(exponent.get_mpz_t(),2);i-- >0;) {
        const Z aa=mod(a*a,n),ab=mod(a*b,n),bb=mod(b*b,n);
        const Z c=mod(t*aa+2*ab,n),d=mod(bb-aa,n);
        if(mpz_tstbit(exponent.get_mpz_t(),i)){a=mod(t*c+d,n);b=-c;}
        else {a=c;b=d;}
    }
    return mod(t*a+2*b,n);
}


#include <array>
#include <vector>
using V=std::array<Z,4>;
V mul(const V& a,const V& b,const Z& N,const Z& L,const Z& K){
 std::array<Z,7> z{};for(size_t i=0;i<4;i++)for(size_t j=0;j<4;j++)z[i+j]+=a[i]*b[j];
 for(int i=6;i>=4;i--){z[i-2]+=L*z[i];z[i-4]-=K*z[i];}
 return {mod(z[0],N),mod(z[1],N),mod(z[2],N),mod(z[3],N)};
}
V qpower(const Z& E,const Z& N,const Z& L,const Z& K,bool window){
 V one={1,0,0,0},x={2,1,0,0},v=one;
 if(!window){for(size_t i=mpz_sizeinbase(E.get_mpz_t(),2);i-- >0;){
   v=mul(v,v,N,L,K);if(mpz_tstbit(E.get_mpz_t(),i)){
    v={mod(2*v[0]-K*v[3],N),mod(v[0]+2*v[1],N),mod(v[1]+2*v[2]+L*v[3],N),mod(v[2]+2*v[3],N)};
   }
 }}else{
  std::array<V,16> table;table[0]=one;for(unsigned i=1;i<16;i++)table[i]=mul(table[i-1],x,N,L,K);
  for(const char c:E.get_str(16)){
   for(unsigned j=0;j<4;j++)v=mul(v,v,N,L,K);
   unsigned d=c<='9'?c-'0':c-'a'+10;if(d)v=mul(v,table[d],N,L,K);
  }
 }
 return v;
}
Z G(const Z&a,const Z&b){Z g;mpz_gcd(g.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return g;}
int main(){
 const Z N=(power(2,3328)+1)/((power(2,256)+1)*13313*39937);
 const std::array<Z,6> fixed{2,10321,13313,39937,Z("1238926361552897"),Z("93461639715357977769163558199606896584051237541638188580280321")};
 Z E=power(N,63),label;unsigned count=0;while(std::cin>>label){if(label<=1)return 3;E*=label;count++;}
 if(count!=206)return 4;
 for(const Z& x:fixed){Z t=1;while(t*x<=N+1)t*=x;E*=t;}
 const unsigned primes[]={5,7,11,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137};
 std::cout<<"exponent "<<mpz_sizeinbase(E.get_mpz_t(),2)<<std::endl;
 for(unsigned d:primes){
  const Z den=Z(4)-d;Z inv;if(!mpz_invert(inv.get_mpz_t(),den.get_mpz_t(),N.get_mpz_t()))return 5;
  const Z t=mod(2*(Z(4)+d)*inv,N),s=scalar(t,E,N),q=quadratic(t,E,N),g=G(s-2,N);
  if(s!=q||g!=1)return 6;
  std::cout<<"quadratic "<<d<<' '<<t<<' '<<s<<' '<<g<<std::endl;
  if(d%4!=1)continue;
  unsigned A=1,B=0;for(;A*A<d;A+=2){for(B=2;B*B+A*A<d;B+=2){}if(A*A+B*B==d)break;}
  if(A*A+B*B!=d)return 7;
  const Z L=d%8==1?Z(d):-Z(d),K=Z(d)*(B/2)*(B/2);
  const auto u=qpower(E,N,L,K,false),v=qpower(E,N,L,K,true);if(u!=v)return 8;
  const Z n=mod(u[1]*u[1]+L*u[1]*u[3]+K*u[3]*u[3],N);
  if(G(n,N)!=1 || G(K,N)!=1 || G(16-4*L+K,N)!=1)return 9;
  std::cout<<"quartic "<<d<<' '<<A<<' '<<B<<' '<<u[1]<<' '<<u[3]<<' '<<n<<' '<<1<<std::endl;
 }
}
