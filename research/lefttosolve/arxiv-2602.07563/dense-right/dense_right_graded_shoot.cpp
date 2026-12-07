// Conjugated shooting verifier for the right semicircle. Disk arithmetic from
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
int idxNow=-1; double radNow=0.;const char* why="none";
inline D inv(D a){double l=a.lb(); if(l<=0){std::cerr<<"zero "<<idxNow<<" "<<radNow<<" "<<why<<" center "<<a.z<<" r "<<a.r<<std::endl;throw std::runtime_error("zero disk");} double xx=a.z.real(),yy=a.z.imag(),den=xx*xx+yy*yy;
 Z centre(xx/den,-yy/den);return safe(centre,a.r/(l*down(mag(a.z))));}
inline D operator/(D a,D b){return a*inv(b);}
inline D operator/(double a,D b){return D(a)*inv(b);}
inline D ball(double l,double h){return safe((l+h)/2,(h-l)/2);}
inline D hull(D a,D b){Z c=(a.z+b.z)*.5;return safe(c,max(mag(c-a.z)+a.r,mag(c-b.z)+b.r));}
#include <array>
using std::array;
template<class T> using V=array<T,2>;
template<class T> using M=array<V<T>,2>;
template<class T> V<T> operator+(V<T>a,V<T>b){return {a[0]+b[0],a[1]+b[1]};}
template<class T> V<T> operator-(V<T>a,V<T>b){return {a[0]-b[0],a[1]-b[1]};}
template<class T> V<T> operator*(T a,V<T>b){return {a*b[0],a*b[1]};}
template<class T> V<T> operator*(M<T>a,V<T>b){return {a[0][0]*b[0]+a[0][1]*b[1],a[1][0]*b[0]+a[1][1]*b[1]};}
template<class T> M<T> operator*(M<T>a,M<T>b){M<T> c{};for(int i=0;i<2;++i)for(int j=0;j<2;++j)c[i][j]=a[i][0]*b[0][j]+a[i][1]*b[1][j];return c;}
M<D> imat(M<D> a){D d=inv(a[0][0]*a[1][1]-a[0][1]*a[1][0]);return {{{d*a[1][1],-d*a[0][1]},{-d*a[1][0],d*a[0][0]}}};}
template<class T>struct Jet {V<T> G,Gx,Gv;M<T> J;T E,Y;};
template<class T>Jet<T> jet(T x,V<T> y,T v){
 T f=y[0],g=y[1],Y=.5+x+v*f*g,E=1.-x-v*f,I=1./Y,U=1./E,Q=1.-v*g*I;
 T a=v*g*I*I,b=v*f*I*I,c=f*g*I*I,p=Q*U*U;
 return {{-I,Q*U},{I*I,v*g*I*I*U+p},{c,(-g*I+v*g*c)*U+f*p},
         {{{a,b},{v*g*a*U+v*p,(-v*I+v*g*b)*U}}},E,Y};
}
// Numeric trajectory components: f,g; four fundamental-matrix entries; two
// spectral sensitivity entries. Only the piecewise spline residual is trusted.
double secondWeight=100.;
using Row=array<Z,8>;
Row deriv(double x,const Row&p,Z v){
 V<Z> yy{p[0],p[1]},sv{p[6],p[7]}; M<Z> m{{{p[2],p[3]},{p[4],p[5]}}};auto j=jet(Z(x),yy,v);
 auto r=j.J*m;auto b=j.J*sv+j.Gv;return {j.G[0],j.G[1],r[0][0],r[0][1],r[1][0],r[1][1],b[0],b[1]};
}
Row add(Row a,double r,Row b){for(int j=0;j<8;++j)a[j]+=r*b[j];return a;}
double knot(int i,int n){double t=double(i)/n;return t*(1./32+(15./32)*t);}
struct Mesh {int n;double h;vector<Row> p,d;};
Mesh trial(int n,Z v,Z&f0){
 const double h=.5/n;Mesh m{n,h,vector<Row>(n+1),vector<Row>(n+1)};
 for(int it=0;it<16;++it){
  m.p[0]={f0,0.,1.,0.,0.,1.,0.,0.};
  for(int i=0;i<n;++i){
   double x=knot(i,n),h=knot(i+1,n)-x; auto a=deriv(x,m.p[i],v),b=deriv(x+.5*h,add(m.p[i],.5*h,a),v);
   auto c=deriv(x+.5*h,add(m.p[i],.5*h,b),v),d=deriv(x+h,add(m.p[i],h,c),v);
   Row y=m.p[i];for(int j=0;j<8;++j)y[j]+=h*(a[j]+2.*b[j]+2.*c[j]+d[j])/6.;m.p[i+1]=y;
  }
  auto end=m.p.back();if(mag(end[0])<1.e-13)break;f0-=end[0]/end[2];if(it==15)throw std::runtime_error("trial iteration");
 }
 auto end=m.p.back();Z t=-end[3]/end[2],sv=-end[6]/end[2];
 for(int i=0;i<=n;++i){
  auto&y=m.p[i];y[3]+=t*y[2];y[5]+=t*y[4];y[6]+=sv*y[2];y[7]+=sv*y[4];
 }
 m.p[n][3]=0.;m.p[n][0]=0.;m.p[n][6]=0.;
 for(int i=0;i<=n;++i)m.d[i]=deriv(knot(i,n),m.p[i],v);
 return m;
}
// Degree-two Taylor models in the spatial position and spectral parameter.
// The first variable is in [0,1], the second in the complex unit disk.
struct A {
 D c,x,p,xx,xp,pp;double r;
 A():r(0){}
 A(double a):c(a),r(0){}
 A(D a):c(a),r(0){}
 double l1()const{return up(x.ub()+p.ub());}
 double l2()const{return up(xx.ub()+xp.ub()+pp.ub());}
 D range()const{
  D mid=c+.5*x+.25*xx;return safe(mid.z,up(mid.r+(.5*x+.5*xx).ub()+(p+.5*xp).ub()+.25*xx.ub()+.5*xp.ub()+pp.ub()+r));
 }
};
A operator+(A a,A b){A t;t.c=a.c+b.c;t.x=a.x+b.x;t.p=a.p+b.p;t.xx=a.xx+b.xx;t.xp=a.xp+b.xp;t.pp=a.pp+b.pp;t.r=up(a.r+b.r);return t;}
A operator-(A a){a.c=-a.c;a.x=-a.x;a.p=-a.p;a.xx=-a.xx;a.xp=-a.xp;a.pp=-a.pp;return a;}
A operator-(A a,A b){return a+(-b);}
A operator*(A a,A b){
 A t;t.c=a.c*b.c;t.x=a.c*b.x+a.x*b.c;t.p=a.c*b.p+a.p*b.c;
 t.xx=a.c*b.xx+a.x*b.x+a.xx*b.c;t.pp=a.c*b.pp+a.p*b.p+a.pp*b.c;
 t.xp=a.c*b.xp+a.x*b.p+a.p*b.x+a.xp*b.c;
 double a1=a.l1(),a2=a.l2(),b1=b.l1(),b2=b.l2();
 t.r=up(a.r*(b.c.ub()+b1+b2+b.r)+(a.c.ub()+a1+a2)*b.r+
         a1*b2+a2*(b1+b2));
 return t;
}
A ainv(A a){
 double l=a.range().lb();if(l<=0)throw std::runtime_error("zero Taylor denominator");
 A t;t.c=inv(a.c);D z2=t.c*t.c,z3=z2*t.c;t.x=-z2*a.x;t.p=-z2*a.p;
 t.xx=z3*a.x*a.x-z2*a.xx;t.xp=2.*z3*a.x*a.p-z2*a.xp;t.pp=z3*a.p*a.p-z2*a.pp;
 A def=A(1.)-a*t;t.r=up(def.range().ub()/l);return t;
}
A operator/(A a,A b){return a*ainv(b);}
struct H {A p,d;};
H spline(double h,Z yl,Z yr,Z dl,Z dr){
 Z slope=(yr-yl)/h;D sec(slope,4.e-16*(std::abs(slope)+1.e-295)),a=3.*sec-2.*D(dl)-D(dr),c=D(dl)+D(dr)-2.*sec;
 // In the left-node coordinate s the only omitted term is the cubic.
 A y{D(yl)},dy{D(dl)};y.x=h*D(dl);y.xx=h*a;y.r=up(h*c.ub());
 dy.x=2.*a;dy.xx=3.*c;
 return {y,dy};
}
struct Proof {Z f0;double inner,outer,drift,minE,minY,maxB,lip,anchor;Z sens0;};
struct Envelope {vector<D> beta,Y,E;D T,AB,e0;};
Proof verify(Mesh&m,D v,double R,bool anchor,Envelope* env=nullptr){
 const int n=m.n;const double h=m.h;D dv(Z(),v.r),vc(v.z);
 V<double> residual{},lips{};double eMin=9,yMin=9,bMax=0;
 vector<D> fints(n),gints(n);
 for(int i=0;i<n;++i){
  double x0=knot(i,n),h=knot(i+1,n)-x0;idxNow=i;radNow=R;why="spline";array<H,8> p;
  for(int j=0;j<8;++j)p[j]=spline(h,m.p[i][j],m.p[i+1][j],m.d[i][j],m.d[i+1][j]);
  A x{x0};x.x=D(h);A va(v.z.real());va.c=D(v.z);va.p=D(v.r);A av;av.p=D(v.r);
  V<A> y{p[0].p,p[1].p},yp{p[0].d,p[1].d},ss{p[6].p,p[7].p},sp{p[6].d,p[7].d};
  M<A> ma{{{p[2].p,p[3].p},{p[4].p,p[5].p}}},map{{{p[2].d,p[3].d},{p[4].d,p[5].d}}};
  M<D> ar;for(int k=0;k<2;++k)for(int l=0;l<2;++l)ar[k][l]=ma[k][l].range();
  why="adjugate";A atdet=ma[0][0]*ma[1][1]-ma[0][1]*ma[1][0];A bi=ainv(atdet);
  M<A> exactAi{{{bi*ma[1][1],-bi*ma[0][1]},{-bi*ma[1][0],bi*ma[0][0]}}};
 V<A> ys=y+av*ss;
  why="basejet";auto jc=jet(x,ys,va);
  A unc;unc.r=R;V<A> yb=ys+ma*V<A>{unc,A(secondWeight)*unc};why="fulljet";auto jr=jet(x,yb,va);
  D EE=jr.E.range(),YY=jr.Y.range();
  why="maxbeta";eMin=min(eMin,EE.lb());yMin=min(yMin,YY.lb());bMax=max(bMax,(D(.5)*inv(YY)*inv(EE)).ub());
  if(anchor){fints[i]=1./YY;gints[i]=jr.G[1].range();}
  if(env){
   A b=.5/(jr.Y*jr.E);D bd=b.range();
   env->beta.push_back(bd);env->Y.push_back(YY);env->E.push_back(EE);
   env->T=env->T+(2.*h)*bd;
   env->AB=env->AB+(2.*h)*((1.-2.*x)*(2.-2.*jr.Y)*b).range();
  }
  V<A> rr=jc.G-yp-av*sp;
  auto r0=exactAi*rr;V<D> r{r0[0].range(),r0[1].range()};
  auto tmp=jr.J*ma;for(int k=0;k<2;++k)for(int l=0;l<2;++l)tmp[k][l]=tmp[k][l]-map[k][l];
  auto L0=exactAi*tmp;M<D>L;for(int k=0;k<2;++k)for(int l=0;l<2;++l)L[k][l]=L0[k][l].range();
  for(int k=0;k<2;++k){double wk=k?secondWeight:1.;residual[k]=up(residual[k]+h*r[k].ub()/wk);
    lips[k]=up(lips[k]+h*up(L[k][0].ub()+secondWeight*L[k][1].ub())/wk);}
 }
 if(env)env->e0=1.-v*(D(m.p[0][0])+dv*D(m.p[0][6])+D(Z(),R));
 double anch=0;
 if(anchor){throw std::runtime_error("use externally proved IVP seam to anchor a graded run");
  D sumF,sumG;vector<D>As(n),Bs(n);
  for(int i=0;i<n;++i){
   D old=i?sumF/double(i):fints[n-1-i];sumF=sumF+fints[n-1-i];As[n-1-i]=hull(old,sumF/double(i+1));
   old=i?sumG/double(i):gints[i];sumG=sumG+gints[i];Bs[i]=hull(old,sumG/double(i+1));
  }
  for(int i=0;i<n;++i)anch=max(anch,(v*As[i]*Bs[i]).ub());
 }
 double e=max(residual[0],residual[1]),l=max(lips[0],lips[1]);double dist= (l<1)?up(e/down(1.-l)):1.e10;
 if(!(eMin>0&&yMin>0&&std::isfinite(dist+bMax+l)))throw std::runtime_error("state bounds");
 return {m.p[0][0],dist,R,up(e+l*R),eMin,yMin,bMax,l,anch,m.p[0][6]};
}
D param(double t,double radius){return safe(Z(4*t/(1+t*t),2*(1-t*t)/(1+t*t)),radius);}
Proof standalone(int n,D v,Mesh& m){
 Z f0=.7-.1*Z(0,1);
 // The route only produces a numeric seed. It has no role in validation.
 double t=v.z.real()/(2.+v.z.imag());
 if(t>.810&&t<=.998){
  static const Z seeds[]={Z(0.525636257536,-0.0680143062482),Z(0.524780042755,-0.0668238358959),Z(0.523935003362,-0.0656231733597),Z(0.523101277128,-0.0644124084377),Z(0.522279001092,-0.0631916302963),Z(0.521468311669,-0.0619609272991),Z(0.520669344758,-0.0607203868271),Z(0.519882235863,-0.0594700950892),Z(0.519107120229,-0.0582101369196),Z(0.51834413299,-0.0569405955644),Z(0.517593409332,-0.0556615524519),Z(0.516855084675,-0.054373086948),Z(0.51612929487,-0.0530752760927),Z(0.515416176419,-0.051768194316),Z(0.51471586672,-0.0504519131297),Z(0.51402850433,-0.049126500793),Z(0.51335422927,-0.0477920219469),Z(0.512693183349,-0.0464485372125),Z(0.51204551054,-0.0450961027493),Z(0.511411357384,-0.043734769765),Z(0.510790873458,-0.042364583971),Z(0.510184211892,-0.0409855849718),Z(0.509591529952,-0.0395978055796),Z(0.50901298971,-0.0382012710383),Z(0.508448758793,-0.0367959981398),Z(0.507899011254,-0.0353819942135),Z(0.507363928562,-0.0339592559603),Z(0.506843700757,-0.0325277680997),Z(0.506338527787,-0.0310875017875),Z(0.505848621086,-0.0296384127505),Z(0.505374205424,-0.0281804390677),Z(0.504915521134,-0.0267134985078),Z(0.50447282677,-0.0252374852985),Z(0.504046402357,-0.0237522661644),Z(0.503636553382,-0.0222576754043),Z(0.50324361578,-0.0207535086877),Z(0.502867962238,-0.0192395151138),Z(0.502510010332,-0.0177153868558),Z(0.502170233212,-0.0161807453703),Z(0.501849173999,-0.0146351225741),Z(0.5015474657,-0.013077934383),Z(0.501265859743,-0.0115084421702),Z(0.501005268562,-0.0099256941007),Z(0.500766832614,-0.00832843068678),Z(0.50055203319,-0.00671492109467),Z(0.500362902234,-0.00508264929961),Z(0.50020229665,-0.0034277362553),Z(0.500074769178,-0.00173729511235)};
  int k=std::clamp(int(256*t)-208,0,int(sizeof(seeds)/sizeof(*seeds))-2);
  double a=256*t-(208+k);f0=(1.-a)*seeds[k]+a*seeds[k+1];
 }else{
 int legs=12;
 for(int j=0;j<legs;++j){double a=double(j)/legs;trial(64,Z(0.,2.)+a*(v.z-Z(0.,2.)),f0);}
 }
 m=trial(n,v.z,f0);auto base=verify(m,v,0.,false);
 for(double r=max(2.e-7,up(3.8*base.inner));r<.1;r*=1.25){
  auto c=verify(m,v,r,false);if(c.lip<1&&up(c.inner*2.5)<r)return c;
 }
 throw std::runtime_error("standalone contraction");
}
double link(const Proof&prev,D oldV,const Proof&c,D v,D seam){
 D pd=D(prev.f0)+(seam-D(oldV.z))*D(prev.sens0),qd=D(c.f0)+(seam-D(v.z))*D(c.sens0);
 return down(c.outer-up((pd-qd).ub()+prev.inner+c.drift));
}
int run(int argc,char**argv){

 static_assert(std::numeric_limits<double>::is_iec559&&std::numeric_limits<double>::digits==53);
 if(argc!=5||std::fegetround()!=FE_TONEAREST)return 3;
 std::feclearexcept(FE_ALL_EXCEPT);
 int N=std::atoi(argv[1]),scale=std::atoi(argv[2]),start=std::atoi(argv[3]),end=std::atoi(argv[4]);
 if(N<8||(N&(N-1))||scale<8||(scale&(scale-1))||start<0||end<=start||end>scale)return 3;
 Proof prev{};D oldV;double maxL=0,minE=9,minY=9,maxB=0,minLink=1,maxR=0,anc=0;
 for(int j=start;j<end;++j){
  double t=(j+.5)/scale;D v=param(t,2./scale),seam=param(double(j)/scale,0.);
  try{
   Mesh m;auto c=standalone(N,v,m);
   if(j==0){
    c.anchor=verify(m,v,c.outer,true).anchor;
    if(c.anchor>=4)throw std::runtime_error("left anchor");
   }
   if(j>start){
    double margin=max(link(prev,oldV,c,v,seam),link(c,v,prev,oldV,seam));
    if(margin<=0)throw std::runtime_error("link");
    minLink=min(minLink,margin);
   }
   minE=min(minE,c.minE);minY=min(minY,c.minY);maxB=max(maxB,c.maxB);maxL=max(maxL,c.lip);maxR=max(maxR,c.outer);anc=max(anc,c.anchor);
   prev=c;oldV=v;
  }catch(const std::exception&e){std::cerr<<"FAIL "<<j<<"/"<<scale<<" "<<e.what()<<"\n";return 2;}
 }
 if(std::fetestexcept(FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW))return 3;
 std::cout<<std::setprecision(12)<<"PASS "<<start<<"/"<<scale<<" "<<end<<"/"<<scale<<" N "<<N<<" lip "<<maxL<<" E "<<minE<<" Y "<<minY<<" beta "<<maxB<<" R "<<maxR<<" link "<<minLink<<" anchor "<<anc<<"\n";
 return 0;
}

int main(int argc,char**argv){
 if(std::getenv("WEIGHT"))secondWeight=std::atof(std::getenv("WEIGHT"));
 if(argc<2||std::string(argv[1])!="join")return run(argc,argv);
 if(argc!=8||std::fegetround()!=FE_TONEAREST)return 3;
 std::feclearexcept(FE_ALL_EXCEPT);
 int n=std::atoi(argv[2]),s=std::atoi(argv[3]),j=std::atoi(argv[4]);
 int n2=std::atoi(argv[5]),s2=std::atoi(argv[6]),j2=std::atoi(argv[7]);
 if(n<8||n2<8||s<8||s2<8||(n&(n-1))||(n2&(n2-1))||(s&(s-1))||(s2&(s2-1))||
    j<0||j>=s||j2<0||j2>=s2||double(j+1)/s!=double(j2)/s2)return 3;
 try{
  D a=param((j+.5)/s,2./s),b=param((j2+.5)/s2,2./s2),seam=param(double(j2)/s2,0.);
  Mesh ma,mb;auto pa=standalone(n,a,ma),pb=standalone(n2,b,mb);
  double margin=max(link(pa,a,pb,b,seam),link(pb,b,pa,a,seam));
  if(!std::isfinite(margin)||std::fetestexcept(FE_INVALID|FE_OVERFLOW|FE_DIVBYZERO))return 3;
  std::cout<<std::setprecision(12)<<"join "<<j2<<"/"<<s2<<" margin "<<margin<<"\n";return margin>0?0:2;
 }catch(const std::exception&e){std::cerr<<e.what()<<"\n";return 2;}
}
