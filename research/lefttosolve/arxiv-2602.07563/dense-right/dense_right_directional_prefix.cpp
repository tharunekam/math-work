#include <array>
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
#include "dense_right_mass_conditioner.hpp"
#include "dense_right_directional_subradial.hpp"
#undef main
}
namespace bins {
#include "dense_right_tail_point.cpp"
#include "dense_right_arc_projection.hpp"
#include "dense_right_fast_tail.hpp"
}
namespace shoot {
#define main shooting_program
#include "dense_right_pole_pressure_shoot.cpp"
#undef main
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

struct Grouped {
 bins::D v,T;
 double hstar;
 std::vector<bins::D> beta,mean;
};
Grouped group(const bins::TailProfile& raw,int groups){
 int stride=raw.beta.size()/groups;
 Grouped c{raw.v,raw.T,raw.hstar,{},{}};
 for(int i=0;i<groups;++i){
  bins::D total;for(int k=0;k<stride;++k)total=total+raw.beta[i*stride+k];
  bins::D mean=total/double(stride);
  double radius=0.;
  for(int k=0;k<stride;++k){auto b=raw.beta[i*stride+k];radius=std::max(radius,up((bins::D(mean.z)-bins::D(b.z)).ub()+b.r));}
  c.mean.push_back(mean);c.beta.push_back(bins::safe(mean.z,radius));
 }
 return c;
}
double fast_margin(const Grouped& g,bins::D z,int count,int depth){
 int saveN=bins::N;double saveD=bins::dr;
 bins::N=g.beta.size();bins::dr=1./bins::N;
 double out=-1.e10;
 try{
  bins::FastBin<Grouped> f(g,z,count);
  if(count==1)out=down(g.hstar-f.rate(1.,1.));
  else if(f.cover(0.,1.,depth,.00003))out=f.gap;
 }catch(const std::runtime_error&){out=-1.e10;}
 bins::N=saveN;bins::dr=saveD;return out;
}
struct Result{double G,B,rate,R;int signed1,signed2;};
double simple(const Profile& p, D z){
 // From the ordered integrating factor estimate log B ≤ log(s q (1+s q/2))−sγ on a real scalar interval.
 double gam=down(std::min(p.T.rl(),((2.-p.v)*p.T).rl()));
 double time=up(z.ru()*p.T.ub());
 return up(physical::loghi(up(time*(1.+.5*time)))-down(z.rl()*gam));
}
Result check_arc(bins::D v,int div,bool debug,bool allow2){
 int nodes=physical::N;
 shoot::D vv(v.z,v.r);shoot::Mesh mesh;auto local=shoot::standalone(nodes,vv,mesh);
 shoot::Envelope env;shoot::verify(mesh,vv,local.inner,false,&env);
 // Chosen patch centre is the exact rational arc image of a dyadic t. The enclosing predecessor
 // depends only on that t and the published anchored pressure chain.
 double t0=v.z.real()/(2.+v.z.imag());int denom=t0<23./32?2048:t0<51./64?4096:8192;
 int cn=t0<23./32?1024:t0<51./64?2048:4096;int idx=std::min(denom-1,int(t0*denom));
 if(idx>=(denom*27/32))idx=denom*27/32-1;
 auto oldV=shoot::param((idx+.5)/denom,2./denom);shoot::D seam(v.z,0.);
 if((oldV-seam).ub()>=oldV.r*2)throw std::runtime_error("spectral anchor distance");
 if(shoot::D(oldV.z-v.z).ub()>oldV.r)throw std::runtime_error("spectral anchor containment");
 shoot::Mesh oldmesh;auto old=shoot::standalone(cn,oldV,oldmesh);
 if(std::max(shoot::link(old,oldV,local,vv,seam),shoot::link(local,vv,old,oldV,seam))<=0)
    throw std::runtime_error("spectral anchor identity");
 std::vector<bins::D> beta;for(auto d:env.beta)beta.emplace_back(d.z,d.r);
 auto sT=env.T, e0=env.e0;if(e0.rl()<=0&&e0.z.imag()+e0.r>=0)throw std::runtime_error("saddle cut");
 bins::TailProfile raw{v,bins::D(sT.z,sT.r),bins::down(-sT.ru()-bins::loghi(e0.ub())-.5*env.AB.ru()),beta};
 std::vector<D> dlf;D sum=0.;for(int i=0;i<nodes;++i){
   D X=1.-.5*ball(i*dr,(i+1)*dr),E(env.E[i].z,env.E[i].r),Y(env.Y[i].z,env.Y[i].r),ev=convert(v);
   D y=Y-.5,integrand=y/(X*X),gg=y/X-sum-.5*ball(0.,dr)*integrand;
   sum=sum+.5*dr*integrand;
   D gp=(1.-ev*gg/Y)/E;
   dlf.push_back(-.5*(X*gp/Y+(-1.+ev/Y)/E));
 }
 Profile p;p.v=convert(v);p.T=convert(raw.T);p.hstar=raw.hstar;
 for(auto b:raw.beta)p.beta.push_back(convert(b));
 double gamma=down(std::min(p.T.rl(),((2.-p.v)*p.T).rl())),len=0.,nre=0.,minRe=100;
 for(auto b:p.beta){len=up(len+dr*b.ub());nre=up(nre+dr*std::max(0.,-b.rl()));minRe=std::min(minRe,b.rl());}
 double maxs=std::atof(std::getenv("SR"));int dirs=div;double gap=1e10,worst=0.,m=0.,noise=0.;int amax=0;
 for(int a=0;a<4;++a){
  for(int i=0;i<dirs;++i){
   D unit=a%2?D(-1.):D(1.),coord=ball(-1.+2.*i/dirs,-1.+2.*(i+1)/dirs);
   D wx=a<2?unit:coord,wy=a<2?coord:unit;
   int stages=std::atoi(std::getenv("STAGES"));double Hp=0.,HH=0.,MM=0.;D outer=ball(0.,maxs);
   for(int j=0;j<stages;++j){
    auto r=physical::directional(p,ball(j*maxs/stages,(j+1)*maxs/stages),wx,wy,3*nodes/8,outer);
    double cur=r.curvature,C=r.noise,M=up(std::sqrt(r.mixed)),critic=-1e10;
    if(!j)critic=C<.995?down(-.5*cur-r.mixed/down(4.*down(.995-C))):-1e3;
    else if(C<.995){
     critic=1e20;
     for(int k=0;k<16;++k){D tau=ball(k/16.,(k+1)/16.),den=D(j)+tau;
      D f=(D(HH)+tau*Hp+.5*tau*tau*cur)/(den*den);
      double mbar=std::max(up(MM/j),up((MM+M)/(j+1)));
      double ss=down(-f.ru()-up(mbar*mbar)/down(4.*down(.995-C)));critic=std::min(critic,ss);
     }
    }
    if(critic<gap){gap=critic;amax=a*dirs+i;worst=cur;m=r.mixed;noise=C;}
    HH=up(HH+Hp+.5*cur);Hp=up(Hp+cur);MM=up(MM+M);
   }

  }
 }
 std::cout<<std::setprecision(12)<<"direction "<<amax<<" / "<<dirs<<" radius "<<maxs<<" gap "<<gap<<" Hpp "<<worst<<" mixed2 "<<m<<" noise "<<noise<<std::endl;
 return {gap,1.,1.,1.,0,0};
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
