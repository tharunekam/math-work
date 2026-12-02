// Exact batched affine-lattice sphere counting for many primitive scalar targets.
// Inputs are deterministic integer Gram tables and exact targets emitted by residual_tail.py.
#include <gmpxx.h>
#include <iostream>
#include <vector>
#include <cstdint>
#include <stdexcept>
using Z=mpz_class;
struct Search{
 int m; long radius;std::uint64_t nodes,points;
 std::vector<Z>d,base,b;std::vector<std::vector<Z>>h;
 static void addsmall(Z&t,const Z&a,long y){if(y>0)mpz_addmul_ui(t.get_mpz_t(),a.get_mpz_t(),y);else mpz_submul_ui(t.get_mpz_t(),a.get_mpz_t(),-y);}
 void walk(int k,const Z&A){++nodes;if(!k){++points;return;}int j=k-1;Z cap=d[j]*(radius*d[k]-A);if(cap<0)return;Z rad,lo,hi,t;mpz_sqrt(rad.get_mpz_t(),cap.get_mpz_t());t=-rad-b[j];mpz_cdiv_q(lo.get_mpz_t(),t.get_mpz_t(),d[k].get_mpz_t());t=rad-b[j];mpz_fdiv_q(hi.get_mpz_t(),t.get_mpz_t(),d[k].get_mpz_t());if(!lo.fits_slong_p()||!hi.fits_slong_p())throw std::runtime_error("coordinate");long il=lo.get_si(),ih=hi.get_si();for(long y=il;y<=ih;++y){Z v=b[j]+y*d[k],na=d[j]*A+v*v;if(!mpz_divisible_p(na.get_mpz_t(),d[k].get_mpz_t()))throw std::runtime_error("nonintegral");mpz_divexact(na.get_mpz_t(),na.get_mpz_t(),d[k].get_mpz_t());if(y)for(int l=0;l<j;++l)addsmall(b[l],h[j][l],y);walk(j,na);if(y)for(int l=0;l<j;++l)addsmall(b[l],h[j][l],-y);}}
 void count(const Z&T){b=base;for(auto&v:b)v*=T;for(int j=m-1;j>=0;--j){Z t=-b[j]+d[j+1]/2,f;mpz_fdiv_q(f.get_mpz_t(),t.get_mpz_t(),d[j+1].get_mpz_t());b[j]+=f*d[j+1];for(int l=0;l<j;++l)mpz_addmul(b[l].get_mpz_t(),h[j][l].get_mpz_t(),f.get_mpz_t());}nodes=0;points=0;walk(m,T*T);}
};
int main(){Search s;std::cin>>s.m;if(!std::cin||s.m<1||s.m>128)return 2;s.d.resize(s.m+1);s.base.resize(s.m);s.h.resize(s.m);for(auto&v:s.d)std::cin>>v;for(auto&v:s.base)std::cin>>v;for(int j=0;j<s.m;++j){s.h[j].resize(j);for(auto&x:s.h[j])std::cin>>x;}Z target;while(std::cin>>target>>s.radius){s.count(target);std::cout<<s.nodes<<' '<<s.points<<'\n';}}
