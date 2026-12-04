#include <gmp.h>
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using std::vector;
using F=uint64_t;
using Poly=vector<F>;
using Mat=std::array<Poly,4>;
constexpr F mersenne=(F(1)<<61)-1;
F modulus=mersenne;
inline F add(F a,F b) {F c=a+b;return c>=modulus?c-modulus:c;}
inline F sub(F a,F b) {return a>=b?a-b:modulus-(b-a);}
inline F mul(F a,F b){
  __uint128_t x=__uint128_t(a)*b;
  if(modulus==mersenne){F y=(F(x)&mersenne)+F(x>>61);return y>=mersenne?y-mersenne:y;}
  return F(x%modulus);
}
F power(F a,F n) {F y=1;while(n){if(n&1)y=mul(y,a);n>>=1;a=mul(a,a);}return y;}
int deg(const Poly& a){return int(a.size())-1;}
void trim(Poly& a){while(!a.empty() && !a.back())a.pop_back();}
Poly plus(Poly a,const Poly& b){
  if(a.size()<b.size())a.resize(b.size());
  for(size_t i=0;i<b.size();++i)a[i]=add(a[i],b[i]);
  trim(a);return a;
}
Poly minus(Poly a,const Poly& b){
  if(a.size()<b.size())a.resize(b.size());
  for(size_t i=0;i<b.size();++i)a[i]=sub(a[i],b[i]);
  trim(a);return a;
}
Poly times(const Poly& a,const Poly& b){
  if(a.empty()||b.empty())return {};
  size_t len=a.size()+b.size()-1;
  Poly r(len,0);
  if(std::min(a.size(),b.size())<25 || a.size()*b.size()<=4096){
    for(size_t i=0;i<a.size();++i)for(size_t j=0;j<b.size();++j)r[i+j]=add(r[i+j],mul(a[i],b[j]));
    return r;
  }
  // Each packed coefficient takes 192 bits; coeffs < 2^61 and lengths < 2^30.
  vector<F> abuf(3*a.size()),bbuf(3*b.size()),out(3*len);
  for(size_t i=0;i<a.size();++i)abuf[3*i]=a[i];
  for(size_t i=0;i<b.size();++i)bbuf[3*i]=b[i];
  mpz_t A,B;
  mpz_inits(A,B,nullptr);
  mpz_import(A,abuf.size(),-1,sizeof(F),0,0,abuf.data());
  mpz_import(B,bbuf.size(),-1,sizeof(F),0,0,bbuf.data());
  mpz_mul(A,A,B);
  size_t used=0; mpz_export(out.data(),&used,-1,sizeof(F),0,0,A);
  mpz_clears(A,B,nullptr);
  if(used>out.size())throw std::logic_error("packing overflow");
  F base64=(modulus==mersenne?8:F((__uint128_t(1)<<64)%modulus));
  F base128=mul(base64,base64);
  for(size_t i=0;i<len;++i) {
    F lo=out[3*i],mi=out[3*i+1],hi=out[3*i+2];
    if(modulus==mersenne){
      lo=(lo&mersenne)+(lo>>61); if(lo>=mersenne)lo-=mersenne;
      mi=(mi&mersenne)+(mi>>61); if(mi>=mersenne)mi-=mersenne;
    } else {lo%=modulus;mi%=modulus;}
    r[i]=add(add(lo,mul(mi,base64)),mul(hi%modulus,base128));
  }
  return r;
}
std::pair<Poly,Poly> divide(Poly a,const Poly& b) {
  if(b.empty())throw std::logic_error("zero divisor");
  if(deg(a)<deg(b))return {{},std::move(a)};
  Poly q(size_t(deg(a)-deg(b)+1));
  F inv=power(b.back(),modulus-2);
  while(!a.empty() && deg(a)>=deg(b)){
    int shift=deg(a)-deg(b);F c=mul(a.back(),inv);q[shift]=c;
    for(size_t i=0;i<b.size();++i)a[size_t(shift)+i]=sub(a[size_t(shift)+i],mul(c,b[i]));
    trim(a);
  }
  return {std::move(q),std::move(a)};
}
Poly high(const Poly& a,int n){
  if(n<0)throw std::logic_error("negative truncation");
  return deg(a)<n?Poly{}:Poly(a.begin()+n,a.end());
}
Mat identity(){return {Poly{1},Poly{},Poly{},Poly{1}};}
Mat matmul(const Mat& l,const Mat& r){
  Mat s;
  for(int i=0;i<2;++i)for(int j=0;j<2;++j)
    s[2*i+j]=plus(times(l[2*i],r[j]),times(l[2*i+1],r[2+j]));
  return s;
}
std::pair<Poly,Poly> apply(const Mat& m,const Poly& a,const Poly& b){
  return {plus(times(m[0],a),times(m[1],b)),plus(times(m[2],a),times(m[3],b))};
}
Mat step(const Mat& m,const Poly& q){
  return {m[2],m[3],minus(m[0],times(q,m[2])),minus(m[1],times(q,m[3]))};
}
// Return the Euclidean prefix ending just after the second degree drops below ceil(deg(a)/2).
Mat hgcd(const Poly& a,const Poly& b,vector<int>& quotient_degrees) {
  int cut=(deg(a)+1)/2;
  if(deg(b)<cut)return identity();
  if(deg(a)<=96){
    Poly u=a,v=b;Mat m=identity();
    while(deg(v)>=cut) {
      auto [q,e]=divide(std::move(u),v);
      quotient_degrees.push_back(deg(q));m=step(m,q);u=std::move(v);v=std::move(e);
    }
    return m;
  }
  Mat r=hgcd(high(a,cut),high(b,cut),quotient_degrees);
  auto [c,d]=apply(r,a,b);
  if(deg(d)<cut)return r;
  auto [q,e]=divide(std::move(c),d);
  quotient_degrees.push_back(deg(q));r=step(r,q);
  int trunc=2*cut-deg(d);
  Mat s=hgcd(high(d,trunc),high(e,trunc),quotient_degrees);
  return matmul(s,r);
}
int letter(uint64_t x){
  static const int nxt[4][2]={{1,2},{2,3},{1,4},{3,2}};
  int q=1;
  if(!x)return q;
  for(int b=63-__builtin_clzll(x);b>=0;--b)q=nxt[q-1][(x>>b)&1];
  return q;
}
int main(int argc,char**argv){
  if(argc<3 || argc>5){std::cerr<<"Usage: fixed_shift N k [prime] [comma-series]\n";return 2;}
  int n=std::stoi(argv[1]);uint64_t k=std::stoull(argv[2]);
  if(n<1||n>(1<<22))return 2;
  if(argc>=4)modulus=std::stoull(argv[3]);
  if(modulus!=mersenne && modulus!=998244353 && modulus!=1000000007 && modulus!=2 && modulus!=3 && modulus!=5 && modulus!=7)return 2;
  auto tick=std::chrono::steady_clock::now();
  Poly a(2*n+1,0),b(2*n,0);a.back()=1;
  if(argc==5){
    std::stringstream inp(argv[4]);std::string token;int i=0;
    while(std::getline(inp,token,',')){if(i>=2*n)return 2;b[2*n-1-i++]=std::stoull(token)%modulus;}
    if(i!=2*n)return 2;
  }else{
    for(int i=0;i<2*n;++i)b[2*n-1-i]=F(letter(k+uint64_t(i)))%modulus;
  }
  trim(b);
  vector<int> chain;
  Mat t=hgcd(a,b,chain);
  auto [c,d]=apply(t,a,b);
  int degree=0;vector<int> normal;
  for(int q:chain){if(q<=0)throw std::logic_error("invalid quotient degree");degree+=q;normal.push_back(degree);}
  if(deg(d)>=n || degree!=2*n-deg(c))throw std::logic_error("half-gcd invariant");
  std::cout<<"{\"n\":"<<n<<",\"k\":"<<k<<",\"prime\":"<<modulus<<",\"through_order_normal_count\":"
           <<std::count_if(normal.begin(),normal.end(),[&](int j){return j<=n;})<<",\"modular_zero_orders\":[";
  bool comma=false;size_t j=0;
  for(int i=1;i<=n;++i){
    while(j<normal.size()&&normal[j]<i)++j;
    if(j<normal.size()&&normal[j]==i)continue;
    if(comma)std::cout<<",";
    comma=true;std::cout<<i;
  }
  std::cout<<"],\"seconds\":"<<std::chrono::duration<double>(std::chrono::steady_clock::now()-tick).count()<<"}\n";
}
