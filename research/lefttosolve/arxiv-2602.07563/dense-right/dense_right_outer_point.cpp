// Reuse the established physical shell estimates and the horizontally continued pressure.
#include <algorithm>
#include <cassert>
#include <cfenv>
#include <cmath>
#include <complex>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>
namespace physical {
#define main physical_rect_program
#include "dense_right_outer_cert.cpp"
#undef main
}
namespace bins {
#include "dense_right_tail_point.cpp"
}
int main(int argc,char** argv){
 if(argc!=6||std::fegetround()!=FE_TONEAREST)return 3;
 int n=std::atoi(argv[1]),div=std::atoi(argv[5]);
 if(n<2||(n&(n-1))||div<1||(div&(div-1)))return 3;
 double re=std::atof(argv[2]),im=std::atof(argv[3]),rad=std::atof(argv[4]);
 auto to_disk=[](bins::D q){return physical::D(q.z,q.r);};
 using namespace physical;
 try{
  std::feclearexcept(FE_ALL_EXCEPT);
  bins::grid(n);bins::dr=1./n;N=n;dr=1./n;dx=.5/n;
  auto raw=bins::obtain(bins::safe(Z(re,im),rad));
  Profile p;p.v=to_disk(raw.v);p.T=to_disk(raw.T);p.hstar=raw.hstar;
  for(auto b:raw.beta)p.beta.push_back(to_disk(b));
  double gamma=std::min(p.T.rl(),((2.-p.v)*p.T).rl()),len=0.;
  for(auto b:p.beta){if(b.rl()<=0)throw std::runtime_error("orientation");len=up(len+dr*b.ub());}
  double small=1./16,large=16.,h=179./128;
  double extlo=up(loghi(up(small*len*(1.+small*len)))+small*len*up(p.v.ub()+1.));
  double time=up(large*p.T.ub()),exthi=up(-large*gamma+loghi(up(time*(1.+time))));
  double G=100.,B=down(p.hstar-std::max(extlo,exthi)),P=100.;
  if(down(large*gamma)<=2||B<=1.e-5)throw std::runtime_error("extreme tails");
  for(int side=0;side<2;++side){
   double a=side?1.:.625,b=side?h:1.;int count=std::ceil((b-a)*div);
   double intM=0.,vmax=0.;
   for(int jj=0;jj<count;++jj){
    int j=side?jj:count-1-jj;
    double lo=a+(b-a)*j/count,hi=a+(b-a)*(j+1)/count;
    auto q=central(p,ball(down(lo),up(hi)));
    double m=up((intM+q.M)/(jj+1));if(jj)m=std::max(m,up(intM/jj));intM=up(intM+q.M);
    vmax=jj?std::max(vmax,q.V):q.V;
    double a0=side?down((h-1.-loghi(h))/up((h-1.)*(h-1.))):.5;
    double den=down(4.*down(2.-q.C));if(den<=0)throw std::runtime_error("central C");
    G=std::min(G,down(down(a0-up(.5*vmax))-up(up(m*m)/den)));
   }
  }
  std::cout<<std::setprecision(12)<<"central "<<G<<" far "<<B<<" cone "<<gamma<<"\n"<<std::flush;
  if(G<=1e-5)return 2;
  for(auto bounds:{std::pair<double,double>{small,.625},{1.65625,large}}){
   for(double lo=bounds.first;lo<bounds.second;){
    double hi=std::min(bounds.second,lo+(lo<2?1.:lo/2)/div);
    P=std::min(P,down(p.hstar-pairupper(p,ball(down(lo),up(hi)))));lo=hi;
   }
  }
  std::cout<<"one-bin tails "<<P<<"\n"<<std::flush;
  if(P<=1.e-5)return 2;
  if(std::fetestexcept(FE_INVALID|FE_OVERFLOW|FE_DIVBYZERO)||!std::isfinite(B+P+G+gamma))return 3;
  return 0;
 }catch(const std::exception&e){std::cout<<e.what()<<"\n";return 2;}
}
