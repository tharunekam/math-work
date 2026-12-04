// Stable scaled Mellin pressure and slope, using reflection of the two marginals.
#define main dense_capgrid_guard_program
#include "dense_left_outer_cert.cpp"
#undef main
struct CGTrial {vector<Z> B;vector<double>w;};
template<class T>struct CGField {vector<T>L,R,LS,RS,V,P,p,newB;T Delta,Z0;};
D phi1(D z){
 double r=z.ub();if(r>2.)throw std::runtime_error("phi1 range");
 D term=1.,s=1.;for(int i=1;i<=32;++i){term=term*z/double(i+1);s=s+term;}
 return safe(s.z,up(s.r+1.e-25));
}
D log1pdiv(D z){
 double r=z.ub();if(r>=.3)throw std::runtime_error("log1p range");
 D term=1.,s=1.;for(int i=1;i<=32;++i){term=-term*z;s=s+term/double(i+1);}
 return safe(s.z,up(s.r+1.e-18)); // .3^33/[34(1-.3)] < 3e-19.
}
Z phi1z(Z z){if(mag(z)>1e-4)return (std::exp(z)-1.)/z;Z t=1.,s=1.;for(int j=1;j<=8;++j){t*=z/double(j+1);s+=t;}return s;}
vector<Z> Kcentre(const vector<Z>& f,Z y){vector<Z>out(N);Z pv=0.,e=std::exp(-y*dr),eh=std::exp(-y*(.5*dr));for(int i=0;i<N;++i){out[i]=f[i]+eh*(pv-f[i]);pv=f[i]+e*(pv-f[i]);}return out;}
vector<D> Kdisk(const vector<D>&f,D y){
 if(y.rl()<=0)throw std::runtime_error("convolution direction");D ef=xexp(-y*dr),ep=xexp(-y*ball(0,dr)),pv=0.;vector<D>out(N);
 for(int i=0;i<N;++i){D c(f[i].z);double re=up(y.ub()*dr*f[i].r);D ai=c+ep*(pv-c),af=c+ef*(pv-c);
  out[i]=safe(ai.z,up(ai.r+re));pv=safe(af.z,up(af.r+re));}
 return out;
}
vector<double>Kup(const vector<double>& f,D y){
 double R=y.ub(),Y=y.rl(),prev=0,dec=up(1./down(1.+dr*Y));if(Y<=0)throw std::runtime_error("positive scan");
 vector<double> out(N);for(int i=0;i<N;++i){
  out[i]=std::min(up(prev+dr*R*f[i]),up(std::max(prev,up(R*f[i]/Y))));
  prev=up(dec*prev+dr*R*f[i]);}return out;
}
CGTrial cgtrial(Z y,Z sig,Z lam){
 Z eta=.5*(1.+sig)*lam,q=.5/(1.+.5*sig),eh=std::exp(-y);
 vector<Z> e(N),B(N,1.),L(N),ls(N),p(N),V(N);vector<double> w(N);
 for(int i=0;i<N;++i){double x=(i+.5)*dr;e[i]=std::exp(-y*x);w[i]=.08+std::exp(-.5*y.real()*x);}
 for(int it=0;it<36;++it){
  for(int i=0;i<N;++i){Z inp=-eta*e[i]*B[N-1-i];L[i]=std::exp(inp);ls[i]=-eta*B[N-1-i]*phi1z(inp);}
  Z d=-1.-(1.-q)*y,prefix=0.;
  for(int i=0;i<N;++i){int j=N-1-i;V[i]=1.-e[i]+y*eh*(prefix+.5*dr*ls[j]);prefix+=dr*ls[j];
   d+=dr*y*(ls[i]*(V[i]+1.-e[i])+q*(L[i]*L[j]-1.));}
  Z norm=1.+eh*d;for(int i=0;i<N;++i)p[i]=L[i]*(V[i]+q*e[i]*L[N-1-i])/norm;
  B=Kcentre(Kcentre(p,y),y);
 }
 return {B,w};
}
CGField<D> cgvalue(D y,D sig,D lam,const CGTrial&t,double r){
 D eta=.5*(1.+sig)*lam,q=.5/(1.+.5*sig),eh=xexp(-y),h=ball(0.,dr);
 vector<D> e(N),B(N),L(N),ls(N),R(N),rs(N),p(N),V(N);
 for(int i=0;i<N;++i){e[i]=xexp(-ball(i*dr,(i+1)*dr)*y);B[i]=D(t.B[i],up(r*t.w[i]));}
 for(int i=0;i<N;++i){D b=-eta*B[N-1-i],z=b*e[i];L[i]=xexp(z);ls[i]=b*phi1(z);}
 D d=-1.-(1.-q)*y,prefix=0.;
 for(int i=0;i<N;++i){int j=N-1-i;R[i]=L[j];rs[i]=ls[j];V[i]=1.-e[i]+y*eh*(prefix+h*rs[i]);prefix=prefix+dr*rs[i];
  d=d+dr*y*(ls[i]*(V[i]+1.-e[i])+q*(L[i]*R[i]-1.));}
 D norm=1.+eh*d;for(int i=0;i<N;++i)p[i]=L[i]*(V[i]+q*e[i]*R[i])/norm;
 auto P=Kdisk(p,y),newB=Kdisk(P,y);return {L,R,ls,rs,V,P,p,newB,d,norm};
}
struct CGProof {CGTrial t;double R,Lip,actual;D slope,free;};
CGProof cgverify(D y,D sig,D lam,double sep=2.){
 auto t=cgtrial(y.z,sig.z,lam.z);auto f=cgvalue(y,sig,lam,t,0.);double res=0.;
 D eta=.5*(1.+sig)*lam,q=.5/(1.+.5*sig),eh=xexp(-y);
 vector<D> e(N);for(int i=0;i<N;++i){e[i]=xexp(-ball(i*dr,(i+1)*dr)*y);if(!std::isfinite(t.w[i])||t.w[i]<=0)throw std::runtime_error("trial");res=max(res,up((f.newB[i]-t.B[i]).ub()/t.w[i]));}
 for(double r=max(.0001,up(sep*res));r<1.8;r*=1.3){
  f=cgvalue(y,sig,lam,t,r);vector<double> ds(N),dv(N),dp(N);double dd=0.,pref=0.;
  for(int i=0;i<N;++i)ds[i]=up(eta.ub()*f.L[i].ub()*t.w[N-1-i]);
  for(int i=0;i<N;++i){int j=N-1-i;pref=up(pref+dr*ds[j]);dv[i]=up((y*eh).ub()*pref);
   dd=up(dd+dr*y.ub()*(ds[i]*(f.V[i]+1.-e[i]).ub()+f.LS[i].ub()*dv[i]
       +(q*eta*f.L[i]*f.R[i]).ub()*(e[i].ub()*t.w[j]+e[j].ub()*t.w[i])));}
  double dl=up(eh.ub()*dd),den=f.Z0.lb();if(den<=0)throw std::runtime_error("normalization");
  for(int i=0;i<N;++i){int j=N-1-i;
   double direct=up(e[i].ub()*ds[i]*f.V[i].ub()+f.L[i].ub()*dv[i]
     +(q*e[i]*eta*f.L[i]*f.R[i]).ub()*(e[i].ub()*t.w[j]+e[j].ub()*t.w[i]));
   dp[i]=up((direct+f.p[i].ub()*dl)/den);
  }
  auto twice=Kup(Kup(dp,y),y);double lip=0.;for(int i=0;i<N;++i)lip=max(lip,up(twice[i]/t.w[i]));
  if(lip>=1.)continue;double err=up(res/down(1.-lip));if(up(sep*err)>=r)continue;
  f=cgvalue(y,sig,lam,t,err);D S=q*f.L[0]/f.Z0,Pf=0.;
  for(int i=0;i<N;++i){int j=N-1-i;
   S=S+dr*y*(eta*f.P[j]*f.p[i]+f.L[i]*f.R[i]*(1.-q-eta*q*e[j]*f.P[i])/f.Z0);
   Pf=Pf+dr*(eta*y)*D(t.B[j],up(err*t.w[j]))*f.p[i];}
  return {t,r,lip,err,S,f.Delta*log1pdiv(eh*f.Delta)+Pf};
 }
 throw std::runtime_error("scaled contraction");
}
#ifndef CAPGRID_FIELD_AS_LIBRARY
int main(int argc,char**argv){
 if(argc!=10||std::fegetround()!=FE_TONEAREST)return 3;std::feclearexcept(FE_ALL_EXCEPT);
 N=std::atoi(argv[1]);if(N<16||(N&(N-1)))return 3;dr=1./N;
 auto d=[](char** a){return safe(Z(std::atof(a[0]),std::atof(a[1])),std::atof(a[2]));};
 try{auto c=cgverify(d(argv+2),d(argv+5),safe(std::atof(argv[8]),std::atof(argv[9])));
  std::cout<<std::setprecision(12)<<"L "<<c.Lip<<" radius "<<c.R<<" err "<<c.actual<<" S "<<c.slope.z<<" +- "<<c.slope.r<<" F "<<c.free.z<<" +- "<<c.free.r<<"\n";
  return !std::isfinite(c.slope.ub()+c.free.ub())||std::fetestexcept(FE_INVALID|FE_OVERFLOW|FE_DIVBYZERO)?3:0;
 }catch(const std::exception&e){std::cout<<e.what()<<"\n";return 2;}
}
#endif
