// Right semicircle pressure verifier. The outward disk primitives are shared with
// dense_left_outer_cert.cpp (b6219bdb858f3e78f1e15a0834672c62f004ec8e).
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
int N=256;double dr,dx;
vector<D> averages(const vector<D>& a,bool reverse){
 vector<D> b(N);D sum;for(int n=0;n<N;++n){int i=reverse?N-1-n:n;
 D old=n?sum/double(n):a[i];sum=sum+a[i];b[i]=hull(old,sum/double(n+1));} return b;}
vector<double> ref_averages(const vector<double>&a,bool reverse){
 vector<double>b(N);double sum=0;for(int n=0;n<N;++n){int i=reverse?N-1-n:n;double old=n?up(sum/n):a[i];
 sum=up(sum+a[i]);b[i]=max(old,up(sum/(n+1)));}return b;}
struct Trial {vector<Z> q;vector<double> wt;};
struct Cell {vector<D> Y,A,B,d;};
struct Verified {Trial trial; vector<double> inner; double radius,Lip,emin,ymin,slack;};
vector<D> ax,xx,wx,sx,s_over_x,w_over_x2;
void grid(int n){
 N=n; dx=.5/N;ax.resize(N);xx.resize(N);wx.resize(N);sx.resize(N);
 s_over_x.resize(N);w_over_x2.resize(N);
 for(int i=0;i<N;++i){
  D x=ball(i*dx,(i+1)*dx); ax[i]=.5+x;xx[i]=1.-x;
  sx[i]=.5-x;wx[i]=x*sx[i];s_over_x[i]=sx[i]/xx[i]; w_over_x2[i]=wx[i]/(xx[i]*xx[i]);
 }
}
template<class S>vector<S> approximate_averages(vector<S> f,bool reverse){
 S sum{};for(int j=0;j<N;++j){int i=reverse?N-1-j:j;
  S half=sum+.5*f[i];sum+=f[i];f[i]=half/(j+.5);}
 return f;
}
Trial select_trial(Z v,vector<Z> q){
 vector<Z> f(N),g(N); vector<double> wt(N,1.),p(N),r(N),m(N),n(N);
 if(q.empty())q.resize(N);
 for(int it=0;it<60;++it){
  for(int i=0;i<N;++i){Z Y=ax[i].z+wx[i].z*q[i]; f[i]=1./Y;g[i]=1./xx[i].z-w_over_x2[i].z*q[i];}
  f=approximate_averages(f,true);g=approximate_averages(g,false);double maxchange=0;
  for(int i=0;i<N;++i){Z d=1.-v*f[i]*s_over_x[i].z, nq=v*f[i]*g[i]/d;maxchange=max(maxchange,mag(nq-q[i]));q[i]=nq;}
  if(maxchange<1.e-12)break;
 }
 for(int i=0;i<N;++i){Z Y=ax[i].z+wx[i].z*q[i],d=1.-v*f[i]*s_over_x[i].z;
  m[i]=mag(v*g[i])/std::norm(d);n[i]=mag(v*f[i]/d);
  p[i]=wx[i].z.real()/std::norm(Y);r[i]=w_over_x2[i].z.real();
 }
 // Perron weight in the positive sensitivity bound. Its accuracy is irrelevant.
 for(int it=0;it<60;++it){
  vector<double> lhs(N),rhs(N);for(int i=0;i<N;++i){lhs[i]=p[i]*wt[i]; rhs[i]=r[i]*wt[i];}
  lhs=approximate_averages(lhs,true);rhs=approximate_averages(rhs,false);
  for(int i=0;i<N;++i)wt[i]=1.+m[i]*lhs[i]+n[i]*rhs[i];
 }
 return {q,wt};
}
Cell enclose(D v,const Trial& t,double rad){
 Cell c;c.Y.resize(N);c.d.resize(N);vector<D> f(N),g(N);
 for(int i=0;i<N;++i){
  D q(t.q[i],up(rad*t.wt[i]));c.Y[i]=ax[i]+wx[i]*q;f[i]=1./c.Y[i];g[i]=1./xx[i]-w_over_x2[i]*q;
 }
 c.A=averages(f,true);c.B=averages(g,false);
 for(int i=0;i<N;++i)c.d[i]=1.-v*c.A[i]*s_over_x[i];
 return c;
}
Verified verify(D v,Trial t,double separation=1.5){
 for(auto b:t.wt)if(!std::isfinite(b)||b<1)throw std::runtime_error("trial weight");
 Cell c=enclose(v,t,0);double residual=0;
 for(int i=0;i<N;++i){
  D defect=v*c.A[i]*c.B[i]/c.d[i]-t.q[i];
  residual=max(residual,up(defect.ub()/t.wt[i]));
 }
 vector<double> lhs(N),rhs(N),inner(N);
 for(double rad=.003;rad<1.;rad*=1.25){
  c=enclose(v,t,rad);double lower_y=8.,lower_e=8.,lip=0.;
  for(int i=0;i<N;++i){
   double y=c.Y[i].lb(),e=c.d[i].lb();
   if(y<=0||e<=0)throw std::runtime_error("map denominator");
   lower_y=min(lower_y,y);lower_e=min(lower_e,(xx[i]*c.d[i]).lb());
   lhs[i]=up(t.wt[i]*wx[i].ub()/down(y*y));rhs[i]=up(t.wt[i]*w_over_x2[i].ub());
  }
  const auto AvR=ref_averages(lhs,true),AvL=ref_averages(rhs,false);
  for(int i=0;i<N;++i){
   double d=c.d[i].lb();double L=up(v.ub()*(c.B[i].ub()*AvR[i]/down(d*d)+c.A[i].ub()*AvL[i]/d)/t.wt[i]);
   lip=max(lip,L);
  }
  if(lip>=1)continue;
  double dist=up(residual/down(1-lip));
  if(up(dist*separation)<rad){
   for(int i=0;i<N;++i)inner[i]=up(dist*t.wt[i]);
   return {t,inner,rad,lip,lower_e,lower_y,down(rad-dist)};
  }
 }
 throw std::runtime_error("contraction");
}
int arc(int argc,char**argv){
 static_assert(std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits==53);
 if(std::fegetround()!=FE_TONEAREST||argc!=4)return 3;
 std::feclearexcept(FE_ALL_EXCEPT);
 const int nodes=std::atoi(argv[1]),n=std::atoi(argv[2]),last=std::atoi(argv[3]);
 if(nodes<=0||(nodes&(nodes-1))||n<=0||(n&(n-1))||last<1||last>n)return 3;
 grid(nodes);Verified prev;double lip=0,emin=8,ymin=8,link=8,rad=0;
 for(int j=0;j<last;++j){
  double t=(j+.5)/n; Z v=Z(4*t,2*(1-t*t))/(1+t*t); D vbox=safe(v,2./n);
  try{
   auto c=verify(vbox,select_trial(v,prev.trial.q));
   for(int i=0;i<N;++i){
    if(!j){if(up(mag(c.trial.q[i])+c.inner[i])>=4)throw std::runtime_error("left anchor");}
    else{
     double d=up((D(prev.trial.q[i])-D(c.trial.q[i])).ub()+prev.inner[i]);
     double margin=down(c.radius-up(d/c.trial.wt[i]));
     if(margin<=0)throw std::runtime_error("link");link=min(link,margin);
    }
   }
   lip=max(lip,c.Lip);emin=min(emin,c.emin);ymin=min(ymin,c.ymin);rad=max(rad,c.radius);
   prev=std::move(c);
  }catch(const std::exception&e){std::cout<<"FAIL at cell "<<j<<"/"<<n<<" "<<e.what()<<"\n";return 2;}
 }
 if(std::fetestexcept(FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW)||!std::isfinite(lip+emin+ymin+link))return 3;
 std::cout<<std::setprecision(12)<<"PASS spatial "<<nodes<<" spectral [0,"<<last<<"/"<<n<<"] Lipschitz "<<lip<<" E "<<emin<<" Y "<<ymin<<" link "<<link<<" maxradius "<<rad<<"\n";
 return 0;
}

double ball_lipschitz(D v){
 Trial t;t.q.assign(N,Z());t.wt.assign(N,1.);
 auto c=enclose(v,t,4.); vector<double> a(N),p(N);
 for(int k=0;k<N;++k){
  double y=c.Y[k].lb();
  if(y<=0)throw std::runtime_error("global Y denominator");
  a[k]=up(wx[k].ub()/down(y*y));p[k]=w_over_x2[k].ub();
 }
 const auto A=ref_averages(a,true),B=ref_averages(p,false);
 double result=0.;
 for(int k=0;k<N;++k){
  double d=c.d[k].lb();if(d<=0)throw std::runtime_error("global E denominator");
  double upper=up(v.ub()*(c.B[k].ub()*A[k]/down(d*d)+c.A[k].ub()*B[k]/d));
  result=max(result,upper);
 }
 if(result>=1)throw std::runtime_error("global uniqueness");
 return result;
}
int rectangle(int argc,char**argv){
 if(argc!=5||std::fegetround()!=FE_TONEAREST)return 3;
 std::feclearexcept(FE_ALL_EXCEPT);
 int nodes=std::atoi(argv[2]),scale=std::atoi(argv[3]),last=std::atoi(argv[4]);
 if(nodes<1||(nodes&(nodes-1))||scale<1||(scale&(scale-1))||last<1||last>2*scale)return 3;
 grid(nodes);double lip=0.,global=0.,norm=0.,emin=8.,ymin=8.,rad=0;
 for(int j=0;j<2*scale;++j){
  Verified prev;
  for(int i=0;i<last;++i){
   Z v((i+.5)/scale,(j+.5)/scale);D vbox=safe(v,1./scale);
   try{
    global=max(global,ball_lipschitz(vbox));
    auto c=verify(vbox,select_trial(v,prev.trial.q));
    for(int k=0;k<N;++k){
     double b=up(mag(c.trial.q[k])+c.inner[k]);if(b>=4)throw std::runtime_error("global ball membership");
     norm=max(norm,b);
    }
    lip=max(lip,c.Lip);emin=min(emin,c.emin);ymin=min(ymin,c.ymin);rad=max(rad,c.radius);
    prev=std::move(c);
   }catch(const std::exception&e){std::cout<<"FAIL at cell ("<<i<<","<<j<<")/"<<scale<<" "<<e.what()<<"\n";return 2;}
  }
 }
 if(std::fetestexcept(FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW)||!std::isfinite(lip+emin+ymin+norm+global))return 3;
 std::cout<<std::setprecision(12)<<"PASS rectangle [0,"<<last<<"/"<<scale<<"] x [0,2] spatial "<<nodes<<" Lipschitz "<<lip<<" E "<<emin<<" Y "<<ymin<<" solution norm "<<norm<<" global Lipschitz "<<global<<" maxradius "<<rad<<"\n";
 return 0;
}
int main(int argc,char**argv){if(argc>1&&std::string(argv[1])=="rect")return rectangle(argc,argv);return arc(argc,argv);}
