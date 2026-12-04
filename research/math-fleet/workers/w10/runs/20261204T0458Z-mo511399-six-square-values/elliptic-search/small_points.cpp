#include <gmpxx.h>
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using Z=mpz_class;
struct Residues{
 int p,a,b,c;std::vector<unsigned char> squares,allowed;
 Residues(int prime,const Z&A,const Z&B,const Z&C):p(prime),a(mpz_fdiv_ui(A.get_mpz_t(),p)),b(mpz_fdiv_ui(B.get_mpz_t(),p)),c(mpz_fdiv_ui(C.get_mpz_t(),p)),squares(p),allowed(p*p){
  for(int n=0;n<p;n++)squares[n*n%p]=1;
  for(int v=0;v<p;v++)for(int u=0;u<p;u++)
   allowed[v*p+u]=squares[(long long)v*(a*u+v)%p*(b*u+v)%p*(c*u+v)%p];
 }
 bool ok(int u,int v)const {int r=u%p;if(r<0)r+=p;return allowed[(v%p)*p+r];}
};
static void scan(const Z&t,int U,int V,const std::string&mode){
 Z b=12*t+7,c=12*t*t+19*t+8,h=1;
 if(mode=="t")h=t;
 else if(mode=="tplus1")h=t+1;
 else if(mode=="4tplus1")h=4*t+1;
 else if(mode=="b")h=b;
 else if(mode=="c")h=c;
 else if(mode!="one")throw std::runtime_error("unknown scaling");
 Z d=b*c*h, bh=b*h, ch=c*h;
 std::vector<Residues> base,extra;
 for(int p:{3,5,7,11,13})base.emplace_back(p,h,bh,ch);
 for(int p:{17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89})extra.emplace_back(p,h,bh,ch);
 const int M=15015;long long vct=0,exact=0,hits=0;
 for(int v=1;v<=V;v++){
  auto g=mpz_gcd_ui(nullptr,d.get_mpz_t(),v);int w=v/g,h=std::sqrt(w);
  if(h*h!=w)continue;
  ++vct;
  const int low=-std::min(v,U);
  for(int j=0;j<M;j++){
   if(!std::all_of(base.begin(),base.end(),[j,v](const auto& r){return r.ok(j,v);}))continue;
   int u0=j+((low-j)/M)*M;
   if(u0<low)u0+=M;
   for(int u=u0;u<=U;u+=M){
    if(!std::all_of(extra.begin(),extra.end(),[u,v](const auto& r){return r.ok(u,v);}))continue;
    if(std::gcd(u,v)!=1)continue;
    ++exact;Z n=Z(v)*(h*u+v)*(bh*u+v)*(ch*u+v);
    if(n<0||!mpz_perfect_square_p(n.get_mpz_t()))continue;
    ++hits;Z sq;mpz_sqrt(sq.get_mpz_t(),n.get_mpz_t());
    std::cout<<t<<'\t'<<b<<'\t'<<c<<'\t'<<h*u<<'\t'<<v<<'\t'<<sq<<'\n';
   }
  }
 }
 std::cerr<<"t "<<t<<" scale "<<h<<" denominators "<<vct<<" exact_checks "<<exact<<" rational_x "<<hits<<'\n';
}
int main(int argc,char**argv){
 if(argc<4)return 1;int U=std::stoi(argv[1]),V=std::stoi(argv[2]);
 int first=3;std::string mode="one";if(std::string(argv[3])=="--scale"){if(argc<6)return 2;mode=argv[4];first=5;}
 for(int i=first;i<argc;i++)scan(Z(argv[i]),U,V,mode);
}
