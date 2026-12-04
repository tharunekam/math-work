#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
#include <gmpxx.h>
using I=__int128_t;
using ll=long long;
struct Md{
 int p;
 std::vector<int> cube;
 std::vector<bool> ok;
 Md(int m):p(m),cube(m),ok(m){for(int i=0;i<m;++i){cube[i]=1ll*i*i*i%m;ok[cube[i]]=true;}}
 bool possible(ll a,ll x,ll y) const{
  int aa=a%p,xx=x%p,yy=y%p,A=cube[aa],X=cube[xx],Y=cube[yy];
  int dx=(A+X)%p,dy=(A+Y)%p;
  int nx=xx*((2*A-X+p)%p)%p,ny=yy*((2*A-Y+p)%p)%p;
  int s=(cube[nx*dy%p]+cube[ny*dx%p]-cube[aa*dx%p*dy%p]+p)%p;
  return ok[s];
 }
};
static mpz_class mz(ll a){return mpz_class((long)a);}
static mpz_class cb(mpz_class a){mpz_pow_ui(a.get_mpz_t(),a.get_mpz_t(),3);return a;}
void exact(ll a,ll x,ll y,ll d,int p,int q,int r){
 mpz_class A=cb(mz(a)),X=cb(mz(x)),Y=cb(mz(y)),dx=A+X,dy=A+Y;
 mpz_class nx=mz(x)*(2*A-X),ny=mz(y)*(2*A-Y);
 mpz_class v=cb(nx*dy)+cb(ny*dx)-cb(mz(a)*dx*dy);
 if(v<=0)return;
 mpz_class z;
 if(mpz_root(z.get_mpz_t(),v.get_mpz_t(),3)){
  std::vector<mpq_class> roots={mz(a),mz(x),mpq_class(ny,dy),mz(y),mz(d),mpq_class(mz(a)*(2*Y-A),dy),mpq_class(nx,dx),mpq_class(mz(a)*(2*X-A),dx),mpq_class(z,dx*dy)};
  for(auto& v:roots)v.canonicalize();
  auto copy=roots;std::sort(copy.begin(),copy.end());
  if(std::adjacent_find(copy.begin(),copy.end())==copy.end()){
   std::cout<<"WITNESS "<<p<<" "<<q<<" "<<r<<" ";
   for(auto v:roots)std::cout<<v<<" ";std::cout<<"\n";std::cout.flush();
  }
 }
}
int main(int argc,char**argv){
 const int h=std::atoi(argv[1]);
 std::vector<Md> primes;for(int v:{19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181,193,199,211,223})primes.emplace_back(v);
 uint64_t parameters=0,nondegenerate=0,positive=0,surviving=0;
 auto t=std::chrono::steady_clock::now();
 for(int r=1;r<=h;++r)for(int p=-h;p<=h;++p)for(int q=1;q<=h;++q){
  if(std::gcd(r,std::gcd(p,q))>1)continue;
  ++parameters;
  ll k=1ll*p*p+3ll*q*q,rc=1ll*r*r*r;
  std::array<ll,4> coeff={r*(rc-(p-3ll*q)*k),r*((p+3ll*q)*k-rc),k*k-rc*(p+3ll*q),rc*(p-3ll*q)-k*k};
  int pos=0;bool valid=true;
  for(ll z:coeff){pos+=(z>0);if(z==0)valid=false;}
  if(!valid||pos!=2)continue;
  for(auto& z:coeff)z=std::abs(z);
  std::sort(coeff.begin(),coeff.end());
  if(std::adjacent_find(coeff.begin(),coeff.end())!=coeff.end())continue;
  ++nondegenerate;
  ll g=std::gcd(std::gcd(coeff[0],coeff[1]),std::gcd(coeff[2],coeff[3]));
  for(auto& z:coeff)z/=g;
  std::array<I,4> cubes;
  for(int i=0;i<4;++i)cubes[i]=(I)coeff[i]*coeff[i]*coeff[i];
  if(cubes[0]+cubes[3]!=cubes[1]+cubes[2])abort();
  for(int i=0;i<4;i++){
   int j=i^1,k=i^2,l=i^3;
   I A=cubes[i],X=cubes[j],Y=cubes[k];
   if(2*A<=X || 2*A<=Y || A>=2*X || A>=2*Y)continue;
   ++positive;
   bool ok=true;
   for(auto& md:primes){if(!md.possible(coeff[i],coeff[j],coeff[k])){ok=false;break;}}
   if(!ok)continue;
   ++surviving;
   exact(coeff[i],coeff[j],coeff[k],coeff[l],p,q,r);
  }
 }
 std::cout<<"H "<<h<<" primitive_parameter_triples "<<parameters<<" positive_distinct_seeds "<<nondegenerate<<" both_tangents_positive "<<positive<<" survived_modular_sieve "<<surviving<<" seconds "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count()<<"\n";
}
