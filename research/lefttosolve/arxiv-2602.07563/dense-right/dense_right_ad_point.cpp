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
#include "dense_right_arc_ad.hpp"
#undef main
}
namespace bins {
#include "dense_right_tail_point.cpp"
#include "dense_right_arc_projection.hpp"
}
using physical::D;
using physical::Z;
using physical::Profile;
using physical::up;
using physical::down;
using physical::ball;
using physical::safe;
using physical::loghi;
using physical::dr;
D convert(bins::D d){return D(d.z,d.r);}
bins::D convert(D d){return bins::D(d.z,d.r);}
bins::TailProfile from_certified(bins::D v, const bins::Verified& cert){
 using namespace bins;
 auto q=cert.trial;
 for(int i=0;i<N;++i)q.wt[i]=cert.inner[i];
 auto c=enclose(v,q,1.); bins::D T,AB,f0; vector<bins::D>beta(N);
 for(int i=0;i<N;++i){
  bins::D x=1.-xx[i],y=x+wx[i]*bins::D(q.q[i],q.wt[i]);
  bins::D E=xx[i]*c.d[i];beta[i]=.5/(c.Y[i]*E);
  T=T+bins::dr*beta[i];f0=f0+dx/c.Y[i];AB=AB+bins::dr*(1.-2.*x)*(1.-2.*y)*beta[i];
 }
 bins::D e0=1.-v*f0;
 if(e0.rl()<=0 && bins::up(e0.z.imag()+e0.r)>=0)throw std::runtime_error("saddle cut");
 return {v,T,bins::down(-T.ru()-bins::loghi(e0.ub())-.5*AB.ru()),beta};
}
struct Result{double G,B,rate,R;int signed1,signed2;};
double simple(const Profile& p, D z){
 // From the ordered integrating factor estimate log B ≤ log(s q (1+s q/2))−sγ on a real scalar interval.
 double gam=down(std::min(p.T.rl(),((2.-p.v)*p.T).rl()));
 double time=up(z.ru()*p.T.ub());
 return up(physical::loghi(up(time*(1.+.5*time)))-down(z.rl()*gam));
}
Result check_arc(bins::D v,int div,bool debug,bool allow2){
 int nodes=physical::N, reference=1024;
 bins::grid(reference);auto coarse=bins::verify(v,bins::select_trial(v.z,{}),2.);
 bins::grid(nodes);auto cert=bins::verify(v,bins::select_trial(v.z,{}));
 for(int i=0;i<nodes;++i){int c=i/(nodes/reference);double d=up((bins::D(cert.trial.q[i])-bins::D(coarse.trial.q[c])).ub()+cert.inner[i]);
  if(up(d/coarse.trial.wt[c])>=coarse.radius)throw std::runtime_error("fine identification");}

 auto raw=from_certified(v,cert);
 Profile p;p.v=convert(v);p.T=convert(raw.T);p.hstar=raw.hstar;
 for(auto b:raw.beta)p.beta.push_back(convert(b));
 double gamma=down(std::min(p.T.rl(),((2.-p.v)*p.T).rl())),len=0.,nre=0.,minRe=100;
 for(auto b:p.beta){len=up(len+dr*b.ub());nre=up(nre+dr*std::max(0.,-b.rl()));minRe=std::min(minRe,b.rl());}
 double left=.375,low=1.,high=2.,sm=1./16,lg=16.;
 double small=up(loghi(up(sm*len*(1.+sm*len)))+sm*len*up(p.v.ub()+1.)+sm*nre/8.);
 double B=down(p.hstar-std::max(small,simple(p,D(lg))));
 if(down(lg*gamma)<=2||B<=1.e-5)throw std::runtime_error("extremes");
 double G=100.,R=1.; int signed1=0,signed2=0;
 for(int side=0;side<2;++side){
  int n=side?int((high-1)*div):int((1-left)*div);double intM=0.,VM=0.;
  for(int j=0;j<n;++j){
   double l=side?1.+double(j)/div:1.-double(j+1)/div,t=l+1./div;
   auto a=physical::centralAD(p,ball(down(l),up(t)));VM=j?std::max(VM,a.V):a.V;
   double m=up((intM+a.M)/(j+1));if(j)m=std::max(m,up(intM/j));intM=up(intM+a.M);
   double den=down(4.*down(1.-a.C)),a0=.5;
   if(side)a0=down((t-1.-loghi(t))/up((t-1.)*(t-1.)));
   double g=den>0?down(down(a0-up(.5*VM))-up(up(m*m)/den)):-1.;
   if(g<.002)break;
   G=std::min(G,g);if(side)R=t;else low=l;
  }
 }
 if(debug)std::cout<<"central R "<<R<<" G "<<G<<" hstar "<<p.hstar<<" minRe "<<minRe<<"\n"<<std::flush;
 if(R<=1||low>=1)throw std::runtime_error("no upper Gaussian");
 for(auto limits:{std::pair<double,double>{sm,low},{R,lg}}){
  for(double lo=limits.first;lo<limits.second;){
   double hi=std::min(limits.second,lo+(lo<2?1.:lo/2)/div);
   D z=ball(down(lo),up(hi));double margin=down(p.hstar-simple(p,z));
   if(margin<1.e-5 && minRe>0)margin=std::max(margin,down(p.hstar-physical::pairupper(p,z)));
   if(margin<1.e-5 && (bins::D(.75)-v).lb()>.03){
    bins::OneBinProjection<bins::TailProfile> bin(raw,convert(z));margin=std::max(margin,down(p.hstar-bin.rate(1.,1.)));++signed1;
   }
   if(margin<1.e-5 && allow2){
    double two=bins::right_two_bin_margin(raw,convert(z),12,2.e-5);
    ++signed2;if(two>0)margin=std::max(margin,down(two+2.e-5));
   }
   if(margin<1.e-5){if(debug)std::cout<<"failed tail "<<lo<<" "<<margin<<"\n";throw std::runtime_error("finite tail");}
   B=std::min(B,margin);lo=hi;
  }
 }
 return {down(G-1.e-5),down(B-1.e-5),gamma,R,signed1,signed2};
}
bins::D spectral(int sy,int d,int j){
 assert(d>=0&&d<24&&j>=0&&j<(1<<d));double w=std::ldexp(1.,-d),t=(j+.5)*w;
 if(sy==1){double x=5./16+t*(3./16);return bins::safe(Z(4*x/(1+x*x),2*(1-x*x)/(1+x*x)),up(w*3./8));}
 if(sy==2){double x=t*5./16;return bins::safe(Z(4*x/(1+x*x),2*(1-x*x)/(1+x*x)),up(w*5./8));}
 throw std::runtime_error("segment");
}
int link(){
 bins::grid(1024);int sy,d,j;bool seen=false;bins::Verified prev;double slack=10;
 while(std::cin>>sy>>d>>j){
  auto v=spectral(sy,d,j);auto cur=bins::verify(v,bins::select_trial(v.z,{}),2.);
  for(int i=0;i<bins::N;++i){
   if(!seen){if(up(bins::D(cur.trial.q[i]).ub()+cur.inner[i])>=4)throw std::runtime_error("anchor");}
   else {double dist=up((bins::D(prev.trial.q[i])-bins::D(cur.trial.q[i])).ub()+prev.inner[i]);double margin=down(cur.radius-up(dist/cur.trial.wt[i]));
    if(margin<=0)throw std::runtime_error("link");slack=std::min(slack,margin);}
  }
  seen=true;prev=std::move(cur);
 }
 if(!seen)throw std::runtime_error("empty");
 auto vend=bins::safe(Z(1.6,1.2),.000125);
 auto end=bins::verify(vend,bins::select_trial(vend.z,{}),2.);
 for(int i=0;i<bins::N;++i){double dist=up((bins::D(prev.trial.q[i])-bins::D(end.trial.q[i])).ub()+prev.inner[i]);double mar=down(end.radius-up(dist/end.trial.wt[i]));
  if(mar<=0)throw std::runtime_error("target link");slack=std::min(slack,mar);}

 if(!std::isfinite(slack)||std::fetestexcept(FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW))return 3;
 std::cout<<std::setprecision(12)<<"pressure overlap "<<slack<<"\n";return 0;
}
int main(int argc,char**argv){
 if(std::fegetround()!=FE_TONEAREST)return 3;std::feclearexcept(FE_ALL_EXCEPT);
 try{
 if(argc==2&&std::string(argv[1])=="link")return link();
 if(argc!=7&&argc!=8)return 3;
 bool box=argc==8&&std::string(argv[1])=="box";
 int n=std::atoi(argv[box?5:1]),div=std::atoi(argv[box?6:5]);
 if(n<1024||(n&(n-1))||div<16||(div&(div-1)))return 3;
 physical::N=n;physical::dr=1./n;physical::dx=.5/n;bins::grid(n);bins::dr=1./n;
 bins::D v=box?spectral(std::atoi(argv[2]),std::atoi(argv[3]),std::atoi(argv[4])):
  bins::safe(Z(std::atof(argv[2]),std::atof(argv[3])),std::atof(argv[4]));
 auto c=check_arc(v,div,!box,std::atoi(argv[box?7:6]));
 if(!std::isfinite(c.G+c.B+c.rate)||std::fetestexcept(FE_INVALID|FE_OVERFLOW|FE_DIVBYZERO))return 3;
 if(c.G<=0||c.B<=0||c.rate<=0)return 2;
 std::cout<<std::setprecision(12)<<"PASS "<<c.G<<" "<<c.B<<" "<<c.rate<<" R "<<c.R<<" projected "<<c.signed1<<" two "<<c.signed2<<"\n";return 0;
 }catch(const std::exception&e){std::cout<<e.what()<<"\n";return 2;}
}
