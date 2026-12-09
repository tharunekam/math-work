// Complex two-field enclosures for the limiting balanced Mellin pressure.
#define main inherited_primitives_program
#include "dense_left_outer_cert.cpp"
#undef main
using dvec=vector<double>;using zvec=vector<Z>;using Dvec=vector<D>;
template<typename S> vector<S> mscan(const vector<S>& v,bool rev){
 vector<S> out(N);S sum{};for(int j=0;j<N;++j){int i=rev?N-1-j:j;out[i]=sum+.5*dr*v[i];sum+=dr*v[i];}return out;
}
Dvec oscan(const Dvec&v,bool rev){
 Dvec out(N);D sum=0.,h=ball(0.,dr);for(int j=0;j<N;++j){int i=rev?N-1-j:j;out[i]=sum+h*v[i];sum=sum+dr*v[i];}return out;
}
dvec scanupper(const dvec&v,bool rev){
 dvec out(N);double sum=0;for(int j=0;j<N;++j){int i=rev?N-1-j:j;sum=up(sum+dr*v[i]);out[i]=sum;}return out;
}
struct FTrial {zvec a,b;dvec wa,wb;};
struct FM {Dvec a,b,ps,pm,u,v,diag;D Z,ep,freeextra;};
struct FR {FTrial t;dvec ra,rb;double rad,lip;D slope;double hlo,hhi;};
FTrial ftrial(Z y,Z sig,Z l){
 Z c=.5*(1.+sig)*y*l, q=.5/(1.+.5*sig);zvec a(N),b(N),u(N),v(N),diag(N),ps(N),pm(N);Z Z0=0.;
 for(int j=0;j<30;++j){
  for(int i=0;i<N;++i){double x=(i+.5)*dr;u[i]=y*y*std::exp(-(1-x)*y-c*a[i]);v[i]=std::exp(-x*y-c*b[i]);diag[i]=q*y*std::exp(-y-c*(a[i]+b[i]));}
  auto V=mscan(v,false),U=mscan(u,true);Z0=0.;for(int i=0;i<N;++i){ps[i]=u[i]*V[i]+diag[i];pm[i]=v[i]*U[i]+diag[i];Z0+=dr*ps[i];}
  a=mscan(mscan(pm,true),true);b=mscan(mscan(ps,false),false);for(int i=0;i<N;++i){a[i]/=Z0;b[i]/=Z0;}
 }
 dvec wa(N,1),wb(N,1),us(N),vs(N),g(N),pu(N),mu(N),vv(N),uu(N);
 for(int i=0;i<N;++i){us[i]=mag(u[i]);vs[i]=mag(v[i]);g[i]=mag(diag[i]);}
 auto V=mscan(vs,false),U=mscan(us,true);
 for(int j=0;j<60;++j){
  for(int i=0;i<N;++i){vv[i]=vs[i]*wb[i];uu[i]=us[i]*wa[i];}auto vb=mscan(vv,false),ua=mscan(uu,true);
  double total=0.;for(int i=0;i<N;++i){double t=g[i]*(wa[i]+wb[i]);pu[i]=us[i]*(wa[i]*V[i]+vb[i])+t;mu[i]=vs[i]*(wb[i]*U[i]+ua[i])+t;total+=dr*pu[i];}
  auto ar=mscan(mscan(mu,true),true),br=mscan(mscan(pu,false),false);
  for(int i=0;i<N;++i){double x=(i+.5)*dr;wa[i]=std::exp(-.5*y.real()*x)*(1.001-x)+mag(c)/mag(Z0)*(ar[i]+mag(a[i])*total);wb[i]=std::exp(-.5*y.real()*(1.-x))*(.001+x)+mag(c)/mag(Z0)*(br[i]+mag(b[i])*total);}
 }
 return {a,b,wa,wb};
}
FM fvalue(D y,D sig,D l,const FTrial&t,double rad){
 D c=.5*(1.+sig)*y*l,q=.5/(1.+.5*sig);Dvec a(N),b(N),u(N),v(N),diag(N),ps(N),pm(N),u0(N),bdev(N),adev(N),ddev(N);
 for(int i=0;i<N;++i){
  D x=ball(i*dr,(i+1)*dr);a[i]=D(t.a[i],up(rad*t.wa[i]));b[i]=D(t.b[i],up(rad*t.wb[i]));
  u0[i]=y*y*xexp(-(1.-x)*y);D v0=xexp(-x*y),ea=xexp(-c*a[i]),eb=xexp(-c*b[i]);
  u[i]=u0[i]*ea;v[i]=v0*eb;D base=q*y*xexp(-y);diag[i]=base*ea*eb;
  bdev[i]=v0*(eb-1.);adev[i]=ea-1.;ddev[i]=base*(ea*eb-1.);
 }
 auto V=oscan(v,false),U=oscan(u,true),BV=oscan(bdev,false);D Z0=1.-(1.+(1.-q)*y)*xexp(-y),V0=0.,extra=0.;
 for(int i=0;i<N;++i){ps[i]=u[i]*V[i]+diag[i];pm[i]=v[i]*U[i]+diag[i];Z0=Z0+dr*(u0[i]*(adev[i]*V[i]+BV[i])+ddev[i]);V0=V0+dr*v[i];extra=extra+dr*(a[i]*ps[i]+b[i]*pm[i]);}
 // Integrating the derivative of the spatial marginal cancels the two O(1)
 // terms in the endpoint slope and retains its small order e^{-Re y}.
 D eh=xexp(-y),alpha=.5*(1.+sig)*l;
 D ep=q*eh*xexp(-c*a.front())/Z0;
 auto survival=oscan(pm,true),left=oscan(ps,false);
 for(int i=0;i<N;++i){
  ep=ep+dr*(alpha*survival[i]*ps[i]/(Z0*Z0)
   +y*eh*xexp(-c*(a[i]+b[i]))*(1.-q-alpha*q*left[i]/Z0)/Z0);
 }
 auto na=oscan(oscan(pm,true),true),nb=oscan(oscan(ps,false),false);
 for(int i=0;i<N;++i){na[i]=na[i]/Z0;nb[i]=nb[i]/Z0;}
 return {na,nb,ps,pm,u,v,diag,Z0,ep,c*.5*extra/Z0};
}
FR fverify(D y,D sig,D l,double sep=2.){
 auto t=ftrial(y.z,sig.z,l.z);auto f=fvalue(y,sig,l,t,0.);double res=0.;
 for(int i=0;i<N;++i){if(!std::isfinite(t.wa[i]+t.wb[i])||std::min(t.wa[i],t.wb[i])<=0.)throw std::runtime_error("field trial weights");
  res=max({res,up((f.a[i]-t.a[i]).ub()/t.wa[i]),up((f.b[i]-t.b[i]).ub()/t.wb[i])});}
 D c=.5*(1.+sig)*y*l;
 for(double rad=.0001;rad<.2;rad*=1.4){
  if(rad<res*sep)continue;
  f=fvalue(y,sig,l,t,rad);
  dvec us(N),vs(N),g(N),pu(N),mu(N),vv(N),uu(N);
  for(int i=0;i<N;++i){us[i]=f.u[i].ub();vs[i]=f.v[i].ub();g[i]=f.diag[i].ub();vv[i]=up(vs[i]*t.wb[i]);uu[i]=up(us[i]*t.wa[i]);}
  auto V=scanupper(vs,false),U=scanupper(us,true),vb=scanupper(vv,false),ua=scanupper(uu,true);double tot=0.;
  for(int i=0;i<N;++i){double s=up(g[i]*up(t.wa[i]+t.wb[i]));
   pu[i]=up(us[i]*up(t.wa[i]*V[i]+vb[i])+s);mu[i]=up(vs[i]*up(t.wb[i]*U[i]+ua[i])+s);tot=up(tot+dr*pu[i]);}
  auto ar=scanupper(scanupper(mu,true),true),br=scanupper(scanupper(pu,false),false);
  double rat=up(c.ub()/f.Z.lb()),lip=0.;
  for(int i=0;i<N;++i){lip=max({lip,up(rat*(ar[i]+f.a[i].ub()*tot)/t.wa[i]),up(rat*(br[i]+f.b[i].ub()*tot)/t.wb[i])});}
  if(lip>=1)continue;double dist=up(res/down(1.-lip));if(up(sep*dist)>=rad)continue;
  f=fvalue(y,sig,l,t,dist);dvec ra(N),rb(N);for(int i=0;i<N;++i){ra[i]=up(t.wa[i]*dist);rb[i]=up(t.wb[i]*dist);}
  return {t,ra,rb,rad,lip,f.ep,down(loglo(f.Z.lb())+f.freeextra.rl()),up(loghi(f.Z.ub())+f.freeextra.ru())};
 }
 throw std::runtime_error("field contraction");
}
#ifndef MELLIN_FIELD_AS_LIBRARY
int main(int argc,char**argv){
 if(argc!=10||std::fegetround()!=FE_TONEAREST)return 3;N=std::atoi(argv[1]);if(N<=0||(N&(N-1)))return 3;dr=1./N;
 auto z=[](char** a){return safe(Z(std::atof(a[0]),std::atof(a[1])),std::atof(a[2]));};
 D y=z(argv+2),sig=z(argv+5),l=safe(std::atof(argv[8]),std::atof(argv[9]));std::feclearexcept(FE_ALL_EXCEPT);
 try{auto v=fverify(y,sig,l);
 std::cout<<std::setprecision(12)<<"PASS local lip "<<v.lip<<" rad "<<v.rad<<" slope "<<v.slope.z<<" +- "<<v.slope.r<<" H "<<v.hlo<<" "<<v.hhi<<"\n";
 if(!std::isfinite(v.lip+v.slope.ub()+v.hlo+v.hhi)||std::fetestexcept(FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW))return 3;return 0;
 }catch(const std::exception&e){std::cout<<e.what()<<"\n";return 2;}
}

#endif
