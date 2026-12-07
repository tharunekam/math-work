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
#include "dense_right_three_conditioner.hpp"
#undef main
}
namespace bins {
#include "dense_right_tail_point.cpp"
#include "dense_right_arc_projection.hpp"
#include "dense_right_fast_tail.hpp"
#include "dense_right_three_projection.hpp"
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
 double left=.375,low=1.,high=2.,sm=1./16,lg=16.;
 double small=up(loghi(up(sm*len*(1.+sm*len)))+sm*len*up(p.v.ub()+1.)+sm*nre/8.);
 double B=down(p.hstar-std::max(small,simple(p,D(lg))));
 if(down(lg*gamma)<=2||B<=1.e-5)throw std::runtime_error("extremes");
 auto lowGroup=group(raw,256),mid=group(raw,1024);
 auto makeC=[&](const Grouped& g){
  Profile cp=p;cp.beta.clear();std::vector<D> cd;int N=g.beta.size(),stride=nodes/N;
  for(int i=0;i<N;++i){cp.beta.push_back(convert(g.beta[i]));D b=dlf[i*stride];for(int l=1;l<stride;++l)b=physical::hull(b,dlf[i*stride+l]);cd.push_back(b);}
  return std::make_pair(cp,cd);}; auto g2=group(raw,2048);auto g4=group(raw,4096);auto cL=makeC(lowGroup),cM=makeC(mid),c2=makeC(g2),c4=makeC(g4); double G=100.,R=1.; int signed1=0,signed2=0;
 G=.01;R=low=1.;double rad=std::atof(std::getenv("CENTRAL_RADIUS"));
 if(rad!=.0625&&rad!=.125&&rad!=.1875)throw std::runtime_error("central proof radius");
 if(debug)std::cout<<"decomposed center "<<rad<<" hstar "<<p.hstar<<" cone "<<gamma<<std::endl;
 double leftLimit=std::atof(std::getenv("SCALAR_LO")),rightLimit=std::atof(std::getenv("SCALAR_HI"));
 if(!(leftLimit>=sm && leftLimit<rightLimit && rightLimit<=lg))throw std::runtime_error("invalid scalar endpoints");
 for(auto limits:{std::pair<double,double>{leftLimit,rightLimit}}){
  for(double lo=limits.first;lo<limits.second;){
   double step=(lo<2?1.:lo/2)/div;
   if((lo>1.+rad && lo<1.45)||(lo>.7&&lo<1.-rad))step*=.5;
   double hi=std::min(limits.second,lo+step);bool centralBox=lo>=1.-rad&&hi<=1.+rad;
   D z=ball(down(lo),up(hi));bool allowStraight=hi<.94||lo>1.06;double margin=allowStraight?down(p.hstar-simple(p,z)):-1.e10;
   if(allowStraight&&margin<1.e-5){
    D a=physical::realpart((p.v-1.)*p.T);
    if(a.rl()>.15){
     D I=(physical::xexp(a*z)-1.)/a,K=(I-z)/a;
     double q=p.T.ub();auto gain=physical::xexp(-z*physical::realpart(p.T))*q*(I+q*K);
     margin=std::max(margin,down(p.hstar-physical::loghi(gain.ub())));
    }
   }
   if(margin<1.e-5 && minRe>0)margin=std::max(margin,down(p.hstar-physical::pairupper(p,z)));
   if(margin<1.e-5 && (bins::D(.75)-v).lb()>.03){
     double a=fast_margin(lowGroup,convert(z),1,0);if(a<1.e-5)a=std::max(a,fast_margin(mid,convert(z),1,0));margin=std::max(margin,a);++signed1;
   }
   if(margin<1.e-5 && allow2 && lo<6.){
    for(auto* c:{&cL,&cM,&c2,&c4}){int n=c->first.beta.size();
     physical::MassConditioner cond(c->first,c->second,z,3*n/8);
     int n0=bins::N;double h0=bins::dr;bins::N=lowGroup.beta.size();bins::dr=1./bins::N;
     bins::FastBin<Grouped> fast(lowGroup,convert(z),2);
     auto coverMass=[&](auto&& self,double a,double b,int depth)->bool{
      if(centralBox&&a>=.375-rad&&b<=.375+rad)return true;
      try{if(a!=0||b!=1){if(down(p.hstar-fast.rate(a,b))>2.e-5)return true;}}
      catch(const std::runtime_error&){}
      try{if(down(p.hstar-cond.rate(a,b))>2.e-5)return true;}catch(const std::runtime_error&){}
      if(!depth)return false;double m=.5*(a+b);return self(self,a,m,depth-1)&&self(self,m,b,depth-1);
     };
     bool ok=coverMass(coverMass,0.,1.,n>1000?14:8);bins::N=n0;bins::dr=h0;
     if(ok){margin=2.e-5;break;}
    }
   }
   if(margin<1.e-5 && allow2){
    double two=fast_margin(lowGroup,convert(z),2,8);
    if(two<1.e-5)two=std::max(two,fast_margin(mid,convert(z),2,11));
    if(two<1.e-5){double old=bins::right_two_bin_margin(raw,convert(z),12,2.e-5);if(old>0)two=std::max(two,down(old+2.e-5));}
    ++signed2;margin=std::max(margin,two);
   }
   if(margin<1.e-5){
    int saved=bins::N;double savh=bins::dr;bins::N=lowGroup.beta.size();bins::dr=1./bins::N;
    bins::ThreeProjection<Grouped> pc(lowGroup,convert(z),3);physical::ThreeConditioner mc(cL.first,cL.second,z,0),mm(cM.first,cM.second,z,0);
    int count=0;auto cover=[&](auto&& self,double a,double b,double c,double d,int depth)->bool{
     ++count;
     try{if(down(p.hstar-pc.rate(a,b,c,d))>2.e-5)return true;}catch(const std::runtime_error&){}
     try{if(down(p.hstar-mc.rate(a,b,c,d))>2.e-5)return true;}catch(const std::runtime_error&){}
     if(depth<8)try{if(down(p.hstar-mm.rate(a,b,c,d))>2.e-5)return true;}catch(const std::runtime_error&){}
     if(depth==0)return false;
     if(b-a>=d-c){double m=.5*(a+b);return self(self,a,m,c,d,depth-1)&&self(self,m,b,c,d,depth-1);}
     double m=.5*(c+d);return self(self,a,b,c,m,depth-1)&&self(self,a,b,m,d,depth-1);
    };
    bool ok=cover(cover,0.,1.,0.,1.,20);bins::N=saved;bins::dr=savh;
    if(ok)margin=2.e-5;
   }
   if(margin<1.e-5){if(debug)std::cout<<"failed tail "<<lo<<" "<<margin<<"\n";throw std::runtime_error("finite tail");}
   B=std::min(B,margin);lo=hi;if(debug&&int(lo*2048)%128==0)std::cout<<"covered scale "<<lo<<" B "<<B<<std::endl;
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
