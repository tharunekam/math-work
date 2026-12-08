#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Z=mpz_class;
Z norm(const Z& x,const Z& n){Z r;mpz_mod(r.get_mpz_t(),x.get_mpz_t(),n.get_mpz_t());return r;}
Z power(const Z& x,unsigned a){Z z;mpz_pow_ui(z.get_mpz_t(),x.get_mpz_t(),a);return z;}
Z gcd(const Z& x,const Z& n){Z z;mpz_gcd(z.get_mpz_t(),x.get_mpz_t(),n.get_mpz_t());return z;}
Z product(std::vector<Z> xs){if(xs.empty())return 1;while(xs.size()>1){std::vector<Z> ys;ys.reserve((xs.size()+1)/2);for(size_t i=0;i<xs.size();i+=2){if(i+1==xs.size())ys.push_back(xs[i]);else ys.push_back(xs[i]*xs[i+1]);}xs=std::move(ys);}return xs[0];}
Z scalar(const Z& t,const Z& e,const Z& n){Z x=2,y=t;for(size_t i=mpz_sizeinbase(e.get_mpz_t(),2);i-->0;){Z m=norm(x*y-t,n);if(mpz_tstbit(e.get_mpz_t(),i)){x=m;y=norm(y*y-2,n);}else{y=m;x=norm(x*x-2,n);}}return x;}
Z quadratic(const Z& t,const Z& e,const Z& n){Z a=0,b=1;for(size_t i=mpz_sizeinbase(e.get_mpz_t(),2);i-->0;){Z aa=norm(a*a,n),c=norm(t*aa+2*a*b,n),d=norm(b*b-aa,n);if(mpz_tstbit(e.get_mpz_t(),i)){a=norm(t*c+d,n);b=-c;}else{a=c;b=d;}}return norm(t*a+2*b,n);}
using V=std::array<Z,2>;
V mul(const V& x,const V& y,const Z& L,const Z& K,const Z& n){const Z u=x[0]*y[0],v=x[1]*y[1];return {norm(u-K*v,n),norm((x[0]+x[1])*(y[0]+y[1])-u+(L-1)*v,n)};}
V vsqr(const V& x,const Z& L,const Z& K,const Z& n){const Z u=x[1]*x[1];return {norm(x[0]*x[0]-K*u-2,n),norm(2*x[0]*x[1]+L*u,n)};}
int main(int argc,char**argv){
 if(argc!=5)return 2;const std::string dir=argv[1],kind=argv[2];const int part=std::stoi(argv[3]),parts=std::stoi(argv[4]);if(part<0||part>=parts)return 2;
 const Z C=(power(2,3328)+1)/((power(2,256)+1)*13313*39937);
 std::vector<Z> factors;if(kind=="wide"){std::ifstream inf(dir+"/affine-pairs.txt");unsigned j,d;int count=0;while(inf>>j>>d){for(unsigned a=1;a<=59;a+=2)factors.push_back(C*power(Z(j)*d,a)+power(d+1,a));count++;}if(count!=47)return 3;
  std::ifstream labels(dir+"/extra-labels.txt");Z q;unsigned l=0;while(labels>>q){factors.push_back(q);l++;}if(l!=12)return 3;
 }else if(kind=="special"){for(unsigned a=1;a<=59;a+=2)factors.push_back(C*power(8,a)+power(3,a));}else return 2;
 const Z E=product(std::move(factors));const size_t bits=mpz_sizeinbase(E.get_mpz_t(),2);if(bits!=(kind=="wide"?4970015U:93991U))return 4;
 std::ifstream seeds(dir+"/"+kind+"-seeds.txt");std::string ty;unsigned disc;Z t0,t1;int index=0,done=0;
 while(seeds>>ty>>disc>>t0){if(ty=="Q"){if(!(seeds>>t1))return 5;}else if(ty!="S")return 5;if(index++%parts!=part)continue;done++;
  if(ty=="S"){const Z x=scalar(t0,E,C),y=quadratic(t0,E,C),g=gcd(x-2,C);if(x!=y||g!=1)return 6;std::cout<<"S "<<disc<<' '<<bits<<' '<<x<<' '<<y<<' '<<g<<std::endl;}
  else{unsigned a=1,b=0;for(;a*a<disc;a+=2){for(b=2;a*a+b*b<disc;b+=2){}if(a*a+b*b==disc)break;}if(a*a+b*b!=disc)return 7;const Z L=disc%8==1?Z(disc):-Z(disc),K=Z(disc)*(b/2)*(b/2);V t{t0,t1},x{2,0},y=t;
   for(size_t i=bits;i-->0;){V z=mul(x,y,L,K,C);z[0]=norm(z[0]-t[0],C);z[1]=norm(z[1]-t[1],C);if(mpz_tstbit(E.get_mpz_t(),i)){x=z;y=vsqr(y,L,K,C);}else{y=z;x=vsqr(x,L,K,C);}}
   const Z h=x[0]-2,res=norm(h*h+L*h*x[1]+K*x[1]*x[1],C),g=gcd(res,C);if(g!=1)return 8;std::cout<<"Q "<<disc<<' '<<bits<<' '<<x[0]<<' '<<x[1]<<' '<<res<<' '<<g<<std::endl;}
 }
 if(index!=(kind=="wide"?20:44)||done==0)return 9;
}
