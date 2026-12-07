// Outward disk verifier for the scaled physical contour.
#include <algorithm>
#include <cassert>
#include <cfenv>
#ifdef __FAST_MATH__
#error "Build without fast-math"
#endif
#include <cmath>
#include <complex>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>
using Z=std::complex<double>;
using std::vector;
using std::min; using std::max;
constexpr double guard=4.e-14;
inline double mag(Z z){return std::sqrt(z.real()*z.real()+z.imag()*z.imag());}
inline double up(double x){return x+guard*(1+std::abs(x));}
inline double down(double x){return x-guard*(1+std::abs(x));}
struct D {
 Z z; double r;
 D():z(0),r(0){}
 D(double a):z(a),r(0){}
 D(Z a):z(a),r(0){}
 D(Z a,double r_):z(a),r(r_){}
 double ub()const{return up(mag(z)+r);}
 double lb()const{return down(mag(z)-r);}
 double ru()const{return up(z.real()+r);}
 double rl()const{return down(z.real()-r);}
};
inline D safe(Z a,double r){return D(a,up(r+guard*(1+mag(a))));}
inline D operator+(D a,D b){return safe(a.z+b.z,a.r+b.r);}
inline D operator-(D a){return D(-a.z,a.r);}
inline D operator-(D a,D b){return a+(-b);}
inline D operator*(D a,D b){return safe(a.z*b.z,(mag(a.z)+a.r)*b.r+a.r*mag(b.z));}
inline D inv(D a){double l=a.lb(); if(l<=0)throw std::runtime_error("zero disk"); double xx=a.z.real(),yy=a.z.imag(),den=xx*xx+yy*yy;
 Z centre(xx/den,-yy/den);return safe(centre,a.r/(l*down(mag(a.z))));}
inline D operator/(D a,D b){return a*inv(b);}
inline D operator/(double a,D b){return D(a)*inv(b);}
inline D ball(double l,double h){return safe((l+h)/2,(h-l)/2);}
inline D hull(D a,D b){Z c=(a.z+b.z)*.5;return safe(c,max(mag(c-a.z)+a.r,mag(c-b.z)+b.r));}
inline double sq(double a){return up(a*a);}
inline double abreal(D a){return up(std::abs(a.z.real())+a.r);}
inline D realpart(D a){return safe(a.z.real(),a.r);}
inline D xexp(D a){
 // Reduce to a disk inside |z|<=1/4; evaluate centre by Taylor with an explicit tail.
 int m=0;double lim=up(mag(a.z));while(lim>.25){lim*=.5;++m;}
 Z z=std::ldexp(1.,-m)*a.z,t=1.,c=1.;for(int j=1;j<=18;++j){t*=z/double(j);c+=t;}
 D c0=safe(c,2e-14);for(int j=0;j<m;++j)c0=c0*c0;
 // exp(radius)-1 <= radius/(1-radius) for radius<1, with splitting for bigger inputs.
 double R=a.r;int m2=0;while(R>.25){R*=.5;++m2;}
 double growth=up(1/(1-R));for(int j=0;j<m2;++j)growth=up(growth*growth);
 return safe(c0.z,c0.r+up(c0.ub()*up(growth-1)));
}
// log of a positive scalar by binary reduction and atanh series with explicit tiny tail.
inline D logpos(double x){
 if(!(x>0))throw std::runtime_error("bad log");int ex;double m=std::frexp(x,&ex);
 if(m<.75){m*=2;--ex;} double t=(m-1)/(m+1),q=t,s=t;
 for(int j=3;j<=31;j+=2){q*=t*t;s+=q/j;}
 return safe(2*s+ex*.6931471805599453,guard*(std::abs(ex)+1));}
inline double loglo(double x){return logpos(x).rl();}
inline double loghi(double x){return logpos(x).ru();}
int N=256;double dr,dx;
vector<D> averages(const vector<D>& a,bool reverse){
 vector<D> b(N);D sum;for(int n=0;n<N;++n){int i=reverse?N-1-n:n;
 D old=n?sum/double(n):a[i];sum=sum+a[i];b[i]=hull(old,sum/double(n+1));} return b;}
vector<double> ref_averages(const vector<double>&a,bool reverse){
 vector<double>b(N);double sum=0;for(int n=0;n<N;++n){int i=reverse?N-1-n:n;double old=n?up(sum/n):a[i];
 sum=up(sum+a[i]);b[i]=max(old,up(sum/(n+1)));}return b;}
struct Profile{
 D v,T; vector<D> beta;double hstar,rad,cross;vector<Z> centre;double uniq;
};
Profile profile(D v){
 vector<D>x(N),s(N),X(N),a(N),w(N),in1(N),in2(N);
 vector<Z> trial(N),hu(N),hv(N);
 for(int i=0;i<N;++i){x[i]=ball(i*dx,(i+1)*dx);s[i]=.5-x[i];X[i]=1-x[i];a[i]=.5+x[i];w[i]=x[i]*s[i];in1[i]=1/a[i];in2[i]=1/X[i];}
 auto F=averages(in1,true),G=averages(in2,false);vector<D>M(N);
 for(int i=0;i<N;++i)M[i]=v/(1-v*F[i]*s[i]/X[i]);
 for(int n=0;n<24;++n){
  for(int i=0;i<N;++i){double xx=(i+.5)*dx,aa=.5+xx,XX=1-xx;Z h=trial[i]*xx*(.5-xx);hu[i]=h/(aa*(aa+h));hv[i]=h/(XX*XX);}
  Z u=0;for(int i=N;i-->0;){Z c=u+.5*hu[i];u+=hu[i];hu[i]=c*dx;}Z d=0;
  for(int i=0;i<N;++i){Z c=d+.5*hv[i];d+=hv[i];hv[i]=c*dx;}
  for(int i=0;i<N;++i){double xx=(i+.5)*dx,ss=.5-xx,XX=1-xx,ff=-std::log(.5+xx),gg=-std::log(XX);Z h=trial[i]*xx*ss;trial[i]=v.z/(1.-v.z*ff/XX)*(ff*(gg-hv[i])-hu[i]*(gg+h/XX-hv[i]))/(xx*ss);}
 }
 vector<double> err(N),vv(N),uu(N);vector<D>qb(N),Y(N),U,V;
 auto eval=[&](double rad){for(int i=0;i<N;++i){qb[i]=D(trial[i],rad);D h=qb[i]*w[i];Y[i]=a[i]+h;
 in1[i]=h/(Y[i]*a[i]);in2[i]=h/(X[i]*X[i]);} U=averages(in1,true);V=averages(in2,false);};
 eval(0);
 for(int i=0;i<N;++i){D gg=G[i]+qb[i]*s[i]/X[i]-V[i];err[i]=(M[i]*(F[i]*(G[i]-V[i])-U[i]*gg)-qb[i]).ub();vv[i]=(w[i]/(X[i]*X[i])).ub();}
 auto V0=ref_averages(vv,false);
 double rad=.003;bool success=false;
 for(;rad<1;rad*=1.4){eval(rad);for(int i=0;i<N;++i)uu[i]=up(w[i].ub()/down(Y[i].lb()*Y[i].lb()));auto U1=ref_averages(uu,true);
 success=true;for(int i=0;i<N;++i){D gg=G[i]+qb[i]*s[i]/X[i]-V[i];
 double lip=up(M[i].ub()*up(F[i].ub()*V0[i]+U1[i]*gg.ub()+U[i].ub()*up((s[i]/X[i]).ub()+V0[i])));
 if(up(err[i]+rad*lip)>=rad||qb[i].ub()>=4)success=false;}if(success)break;}
 if(!success)throw std::runtime_error("profile radius");
 double uniq=rad;
 for(double r=0.0625;r<=0.5;r*=2) if(r>rad){
  eval(r);for(int i=0;i<N;++i)uu[i]=up(w[i].ub()/down(Y[i].lb()*Y[i].lb()));auto U1=ref_averages(uu,true);
  bool ok=true;for(int i=0;i<N;++i){D gg=G[i]+qb[i]*s[i]/X[i]-V[i];
  double lip=up(M[i].ub()*up(F[i].ub()*V0[i]+U1[i]*gg.ub()+U[i].ub()*up((s[i]/X[i]).ub()+V0[i])));
  if(Y[i].lb()<=0||up(err[i]+r*lip)>=r)ok=false;}if(ok)uniq=r;
 }
 eval(rad);
 vector<D> beta(N);D T,AB;double cross=100;
 for(int i=0;i<N;++i){D E=X[i]-v*(F[i]-U[i])*s[i];beta[i]=.5/(Y[i]*E);T=T+dr*beta[i];
 AB=AB+dr*(1.-2*x[i])*(1.-2*(x[i]+qb[i]*w[i]))*beta[i];
 cross=min(cross,min(((.5-v)*beta[i]).rl(),((1.-v)*beta[i]).rl()));}
 // E(0)=1-v f(0), f(0)=integral of 1/Y.
 D f0;for(int i=0;i<N;++i)f0=f0+dx/Y[i];D e0=1.-v*f0;if(e0.rl()<=0)throw std::runtime_error("E0 winding");
 return {v,T,beta,down(-T.ru()-loghi(e0.ub())-.5*AB.ru()),rad,cross,trial,uniq};
}
struct Block{D h,k,l;};
inline Block advance_eq(Block prev,D v,D w,D X,D b,D span,D full){
 D g=span*b*(X-v), part=full*b*(X-v), e=xexp(-w*g), epart=xexp(-w*part);
 D mp=.5*v/((X-v)*(X-v));
 return {e*prev.h-span*epart*mp,e*(prev.k-g*prev.h)+span*part*epart*mp,
 e*(prev.l-2.*g*prev.k+g*g*prev.h)-span*part*part*epart*mp};
}
inline Block advance(Block prev,D v,D z,D X,D b,D span,D full){
 D g=span*b*(X-v), part=full*b*(X-v), e=xexp(-z*g), ep=xexp(-z*part), forcing=span*v*b*ep;
 return {e*prev.h+forcing*z,e*(prev.k-g*prev.h)+forcing*(1.-z*part),
   e*(prev.l-2.*g*prev.k+g*g*prev.h)+forcing*(z*part*part-2.*part)};
}
// Bound exp(-rho*dr) for previously accumulated terms and all partial-step kernels.
double attenuation(double rho){return rho>=0 ? up(1./down(1.+down(dr*rho))) : xexp(-D(rho)*dr).ru();}
struct Case{double V,M,C;};
Case central(const Profile&p,D z){
 D v=p.v,partial=ball(0,dr);vector<D>J(N),K(N),L(N),kap(N),xx(N),Gs(N),Es(N),Ep(N),Zs(N),Zps(N);
 bool equilibrium=std::abs(v.z.imag())>0.8; Block prev={equilibrium?1.-1./(1.-v):D(0.),0.,0.};D VV;double c1=0,c2=0,extra=0,BL=0,BR=0,Derr=0;
 for(int i=0;i<N;++i){
  D X=1.-.5*ball(i*dr,(i+1)*dr), b=p.beta[i],g=b*(X-v);
  auto step=equilibrium?advance_eq:advance; auto in=step(prev,v,z,X,b,partial,partial);
  prev=step(prev,v,z,X,b,D(dr),partial);
  J[i]=(equilibrium?X/(X-v):D(1.))+in.h;K[i]=in.k;L[i]=in.l;xx[i]=X;kap[i]=z*b;Gs[i]=dr*g;Es[i]=xexp(-z*Gs[i]);Ep[i]=xexp(-z*partial*g);
  D invj=inv(J[i]);VV=VV+dr*(L[i]*invj-(K[i]*invj)*(K[i]*invj));
  D lam=kap[i]*X*invj, forcing=kap[i]*(invj-1.)*.5;
  double rhoL=lam.rl(); D A=1.-ball(i*dr,(i+1)*dr);
  double rhoR=down(rhoL+.5*min((-A*realpart(kap[i])).rl(),((1.-A)*realpart(kap[i])).rl()));
  double ell=attenuation(rhoL), er=attenuation(rhoR), elp=max(ell,1.),erp=max(er,1.);
  double rate=forcing.ub(),bu=up(elp*(BL+dr*rate)),bru=up(erp*(BR+dr*rate));
  double rr=up(.5*kap[i].ub()*bu),du=up(erp*(Derr+dr*rr));
  BL=up(ell*BL+elp*dr*rate);BR=up(er*BR+erp*dr*rate);Derr=up(er*Derr+erp*dr*rr);
  c1=up(c1+.5*dr*max(0.,(kap[i]*invj).ru()));
  c2=up(c2+dr*lam.ub()*bu);
  extra=max(extra,up(du+.5*sq(bru)));
 }
 D zz=0.,zp=0.;double m=0;
 for(int i=N;i-->0;){
  D ij=inv(J[i]),g=p.beta[i]*(xx[i]-v),hh=partial*g;
  D zc=Ep[i]*zz+partial*Ep[i]*ij;D zpc=Ep[i]*(zp-hh*zz)+partial*Ep[i]*(-hh*ij-K[i]*ij*ij);
  D term=p.beta[i]*(xx[i]*ij*(1.-z*K[i]*ij)-(xx[i]-v)
   +.5*((1.-J[i]-z*K[i])*zc+z*(1.-J[i])*zpc)-.5*(2.*ball(i*dr,(i+1)*dr)-1.));
  m=up(m+dr*abreal(term));
  zp=Es[i]*(zp-Gs[i]*zz)+dr*Ep[i]*(-hh*ij-K[i]*ij*ij);zz=Es[i]*zz+dr*Ep[i]*ij;
 }
 return {VV.ru(),m,up(c1+c2+extra)};
}

double pairupper(const Profile&p,D z){
 D v=p.v,partial=ball(0,dr),c=.75;bool eform=(c-v).lb()>.6;
 D m=eform?c/(c-v):D(1.),H=1.-m;
 double err=0,older=0,res=0;
 for(int i=0;i<N;++i){
  D b=z*p.beta[i];D ep=xexp(-partial*b*(c-v)),ef=xexp(-dr*b*(c-v));
  D J=m+H*ep,Hnew=ef*H;
  if(!eform){J=J+partial*b*v*ep;Hnew=Hnew+dr*b*v*ep;} H=Hnew;
  double rho=min(((.5-v)*b).rl(),((1.-v)*b).rl());
  if(b.rl()<=0)throw std::runtime_error("tail Re b");
  double dec=attenuation(rho),fdec=max(dec,1.);
  double slope=up(.25*(b*(1.-J)).ub()), eu=up(fdec*(err+dr*slope));
  err=up(dec*err+fdec*dr*slope);
  double qi=up(dr*b.ub()*up(J.ub()+eu));
  res=up(res+qi*up(qi+2*older));older=up(older/(1+dr*b.rl()/2)+qi);
 }
 return up(-(z*p.T).rl()+.5*loghi(res));
}
struct Ranges{double gauss,tail,minj;};
Ranges check(D v,int sdiv,bool verbose){
 auto p=profile(v);
 if(p.T.rl()<=0||down(min(p.T.rl(),((2.-v)*p.T).rl()))<=0)
 throw std::runtime_error("invalid contour orientation");
 double leh=.625,rgt=1.6484375;
 double gmin=1e3,tmin=1e3;
 for(int h=0;h<2;++h){
  double left=h?1:leh,right=h?rgt:1;int nz=std::ceil((right-left)*sdiv);
  double intM=0,intV=0;
  for(int n=0;n<nz;++n){
   int j=h?n:nz-1-n;
   double lo=left+(right-left)*j/nz,hi=left+(right-left)*(j+1)/nz;
   auto a=central(p,ball(down(lo),up(hi)));
   // All scalar cells have the same exact width. The normalized integral of the
   // piecewise constant M majorant is monotone on a partially traversed cell.
   double avM=up((intM+a.M)/(n+1));
   double mBound=n?max(avM,up(intM/n)):avM;
   // Uniform supremum of V is sufficient, with no issue from negative signed accumulation.
   if(n==0)intV=a.V;else intV=max(intV,a.V);
   double vmax=intV;
   double a0=h?down((rgt-1-loghi(rgt))/up((rgt-1)*(rgt-1))):.5;
   double gap=-1000,C=a.C;
   if(C<2){
    double den=down(4.*down(2.-C));if(den>0)gap=down(down(a0-up(.5*vmax))-up(up(mBound*mBound)/den));
   }
   gmin=min(gmin,gap);intM=up(intM+a.M);
   if(verbose && gap<0)std::cout<<"bad central "<<lo<<" gap "<<gap<<" C "<<C<<" M "<<mBound<<" V "<<vmax<<"\n";
  }
 }
 double len=0,mxb=0;for(auto b:p.beta){len=up(len+dr*b.ub());mxb=max(mxb,b.ub());}
 double small=1./16,large=16;
 double extlo=up(loghi(up(small*len*(1.+small*len)))+small*len*up(p.v.ub()+1.));
 double rate=down(min(p.T.rl(),((2.-p.v)*p.T).rl()));
 double time=up(large*p.T.ub());
 double exthi=up(-large*rate+loghi(up(time*(1.+time))));
 if(down(large*rate)<=2)throw std::runtime_error("large slope");
 tmin=min(down(p.hstar-extlo),down(p.hstar-exthi));
 for(auto lr:{std::pair<double,double>{small,leh},{rgt,large}}){
  for(double left=lr.first;left<lr.second;){
   double width=(left<2?1.:left/2)/sdiv;
   double right=min(lr.second,left+width);
   double val=pairupper(p,ball(down(left),up(right)));
   double margin=down(p.hstar-val);
   if(margin<tmin&&verbose&&margin<0)std::cout<<"bad tail "<<left<<" margin "<<margin<<"\n";
   tmin=min(tmin,margin);
   left=right;
  }
 }
 if(verbose)std::cout<<"profile rad "<<p.rad<<" hstar "<<p.hstar<<" T "<<p.T.z<<" +- "<<p.T.r<<"\n";
 return {down(gmin-1.e-5),down(tmin-1.e-5),rate};
}

int main(int argc,char**argv){
 static_assert(std::numeric_limits<double>::is_iec559&&std::numeric_limits<double>::digits==53);
 if(std::fegetround()!=FE_TONEAREST)return 3;
 std::feclearexcept(FE_ALL_EXCEPT);
 auto spectral=[](int sy,int d,int j){
  double width=std::ldexp(1.,-d),t=(j+.5)*width;assert(d>=0&&d<24&&j>=0&&j<(1<<d));
  // Upper boundary of the natural disk up to the fixed dyadic t=5/32 and vertical chord,
  // and the imaginary diameter for optional checked winding of E0 on the old branch.
  if(sy==0)return safe(Z(0.,2.*t),width);
  if(sy==1){double w=t*(5./32);return safe(Z(4*w/(1+w*w),2*(1-w*w)/(1+w*w)),up((5./16)*width));}
  if(sy==2)return safe(Z(640./1049.,(1998./1049.)*t),up((999./1049.)*width));
  throw std::runtime_error("unknown segment");
 };
 if(argc>1&&std::string(argv[1])=="link"){
  N=std::atoi(argv[2]);dr=1./N;dx=dr/2;assert(N>0&&(N&(N-1))==0);
  int sy,d,j;Profile prev;bool has=false;double minlink=10;
  try{
   while(std::cin>>sy>>d>>j){auto v=spectral(sy,d,j);auto p=profile(v);
    if(!has){for(int i=0;i<N;++i)if(up(D(p.centre[i]).ub()+p.rad)>=4.)throw std::runtime_error("anchor");}
    else{for(int i=0;i<N;++i){double l=down(p.uniq-up((D(p.centre[i])-D(prev.centre[i])).ub()+prev.rad));if(l<=0)throw std::runtime_error("glue");minlink=min(minlink,l);}}
    prev=std::move(p);has=true;
   }
   if(!has)throw std::runtime_error("missing");
   for(int i=0;i<N;++i){double l=down(prev.uniq-up((D(prev.centre[i])-D(std::conj(prev.centre[i]))).ub()+prev.rad));if(l<=0)throw std::runtime_error("real glue");minlink=min(minlink,l);}
   if(!std::isfinite(minlink)||std::fetestexcept(FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW))return 3;
   std::cout<<std::setprecision(12)<<"overlap "<<minlink<<"\n";return 0;
  }catch(const std::exception&e){std::cout<<e.what()<<"\n";return 2;}
 }
 if(argc>1&&std::string(argv[1])=="box"){
   int sy=std::atoi(argv[2]),d=std::atoi(argv[3]),l=std::atoi(argv[4]);N=std::atoi(argv[5]);int sdiv=std::atoi(argv[6]);dr=1./N;dx=dr/2;
   assert(N>0&&(N&(N-1))==0&&sdiv>=2);D v=spectral(sy,d,l);
   try{if(sy==0){auto p=profile(v);if(std::fetestexcept(FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW))return 3;std::cout<<"E0\n";return 0;}
    auto r=check(v,sdiv,false);std::cout<<std::setprecision(12)<<r.gauss<<" "<<r.tail<<" "<<r.minj<<"\n";
    if(std::fetestexcept(FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW)||!std::isfinite(r.gauss)||!std::isfinite(r.tail)||!std::isfinite(r.minj))return 3;
    return r.gauss>0&&r.tail>0&&r.minj>0?0:2;
   }catch(const std::exception&e){std::cout<<e.what()<<"\n";return 2;}
 }
 N=argc>1?std::atoi(argv[1]):512;dr=1./N;dx=dr/2;assert((N&(N-1))==0);
 double vr=argc>2?std::atof(argv[2]):0.,vi=argc>3?std::atof(argv[3]):2.,rad=argc>4?std::atof(argv[4]):0.;
 int sdiv=argc>5?std::atoi(argv[5]):64;
 try{auto r=check(D(Z(vr,vi),rad),sdiv,true);std::cout<<"margins "<<r.gauss<<" "<<r.tail<<" sector "<<r.minj<<"\n";}
 catch(const std::exception&e){std::cerr<<e.what()<<"\n";return 1;}
}
