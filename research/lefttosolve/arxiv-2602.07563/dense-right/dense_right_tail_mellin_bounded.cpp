// Positive one-variable mesh enclosures for the conditional Mellin partition.
// The guarded elementary operations duplicate the tested balanced physical conventions.
#include <algorithm>
#include <cassert>
#include <cfenv>
#include <cmath>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>
#ifdef __FAST_MATH__
#error "Compile without fast-math"
#endif
using std::vector;
const double guard=4.e-14;
double up(double a){return a+guard*(1+std::abs(a));}
double down(double a){return a-guard*(1+std::abs(a));}
double expUpper(double a){
 if(a<0){ // exp(-x) <= 1/lower Taylor positive sum, after exact binary reduction.
  double x=-a;int d=0;while(x>.125){x*=.5;++d;}
  double term=1,sum=1;
  for(int j=1;j<=16;++j){term=std::max(0.,down(term*x/j));sum=down(sum+term);}
  if(sum<=0)throw std::runtime_error("exp lower");
  double e=up(1/sum);for(int i=0;i<d;++i)e=up(e*e);return e;
 }
 int d=0;while(a>.125){a*=.5;++d;}
 double term=1,sum=1;for(int i=1;i<=16;++i){term=up(term*a/i);sum=up(sum+term);}
 // remainder at <=1/8 is below 1e-29
 double e=up(sum+1e-25);for(int i=0;i<d;++i)e=up(e*e);return e;
}
struct State{vector<double>a,b;};
struct Box {
 int N;double h,R,alpha,qabs,den,denDist,atom0,atom1,distfactor;
 vector<double>u,v;
 Box(int n,double yl,double yh,double imag,double sigma,int k):N(n),h(1./n),u(n),v(n){
  R=up(std::sqrt(up(yh*yh+imag*imag)));alpha=up(.5*(1+sigma));
  qabs=up(.5/down(1.-.5*sigma));
  double dabs=up(.5*(1+sigma)/down(1.-.5*sigma)); // d=(1+sigma_complex)/[2(1+sigma_complex/2)]
  den=down(1.-up((1+up(dabs*R))*expUpper(-yl)));
  denDist=down(1.-up(dabs*expUpper(-yl)));if(den<=0||denDist<=0)throw std::runtime_error("zero mark");
  atom0=up(R*qabs*expUpper(-yl)/den);atom1=up(qabs*expUpper(-yl)/denDist);
  distfactor=up(R/denDist); kmin=k;
  for(int i=0;i<N;++i){u[i]=up(up(R*R)*expUpper(up(-yl*(1.-(i+1)*h)))/den);v[i]=expUpper(up(-yl*i*h));}
 }
 int kmin;
 State operator()(const State& inp,double& z0,double& z1)const{
  // a is nonincreasing, b is nondecreasing. Their endpoint suprema enclose the entire cell.
  vector<double>ea(N),eb(N),p(N),m(N),du(N),dv(N);
  for(int i=0;i<N;++i){ea[i]=expUpper(inp.a[i]);eb[i]=expUpper(inp.b[i]);}
  double V=0,U=0,W=0;z0=0.;
  for(int i=0;i<N;++i){
   double vv=up(h*v[i]);V=up(V+up(vv*eb[i]));W=up(W+up(vv*up(eb[i]-1.)));
   double us=up(h*u[i]),da=up(h*atom0);
   p[i]=up(us*ea[i]*V+da*ea[i]*eb[i]);
   z0=up(z0+up(us*up(up(ea[i]-1)*V+W))+up(da*up(up(ea[i]*eb[i])-1.)));
  }
  for(int i=N;i-->0;){
   U=up(U+up(h*u[i]*ea[i]));m[i]=up(h*v[i]*eb[i]*U+h*atom0*ea[i]*eb[i]);
  }
  // One distinguished site. At s=1 the exact root attachment a(1) is zero.
  double distMass=up(atom1*eb[N-1]);z1=up(atom1*up(eb[N-1]-1.));
  for(int i=0;i<N;++i){
   dv[i]=up(h*distfactor*v[i]*eb[i]);distMass=up(distMass+dv[i]);
   z1=up(z1+up(h*distfactor*v[i]*up(eb[i]-1.)));
  }
  double weight=up(up(alpha*R)/.8); // rho=1/5, all tree edges enlarged by (1-rho)^-1
  State out{vector<double>(N),vector<double>(N)};
  // Marginal m of the distinguished includes endpoint atom m=1.
  double mass=up(atom1*eb[N-1]/kmin),acc=0.;
  for(int i=N;i-->0;){mass=up(mass+up(m[i]+dv[i]/kmin));acc=up(acc+h*mass);out.a[i]=up(weight*acc);}
  // Its s=1 atom has exactly zero (m-s)_+ for every current m<=1.
  mass=0;acc=0.;for(int i=0;i<N;++i){mass=up(mass+p[i]);acc=up(acc+h*mass);out.b[i]=up(weight*acc);}
  return out;
 }
};
int main(int argc,char**argv){
 if((argc!=8 && argc!=9) || std::fegetround()!=FE_TONEAREST)return 3;
 static_assert(std::numeric_limits<double>::is_iec559&&std::numeric_limits<double>::digits==53);
 int N=std::atoi(argv[1]),k=std::atoi(argv[2]),parts=std::atoi(argv[7]);double yl=std::atof(argv[3]),yh=std::atof(argv[4]),im=std::atof(argv[5]),sig=std::atof(argv[6]);
 if(N<2||(N&(N-1))||k<1||parts<1||sig<=0||sig>=.2||im<=0||yl<=0||yh<=yl)return 3;
 std::feclearexcept(FE_ALL_EXCEPT);double zm=0,dm=0,smin=1.;
 for(int j=0;j<parts;++j){
  double left=down(yl+(yh-yl)*j/parts),right=up(yl+(yh-yl)*(j+1)/parts);
  double slope=argc==9?std::atof(argv[8]):0.;
  if(slope<0)throw std::runtime_error("positive slope expected");
  double imag=up(im+up(slope*up(right-yl)));
  // Ensures Re(alpha*y)>0 on the entire enclosing spectral disk.
  if(down(left-up(sig*up(std::sqrt(up(right*right+imag*imag)))))<=0)throw std::runtime_error("no repulsive sector");
  Box box(N,left,right,imag,up(sig),k);
  State x{vector<double>(N),vector<double>(N)};double o=0.,d=0.,slack=1.;
  for(int a=0;a<50;++a){auto y=box(x,o,d);for(int i=0;i<N;++i){y.a[i]+=.00002;y.b[i]+=.00002;if(y.a[i]>40||y.b[i]>40)throw std::runtime_error("trial diverged");}x=std::move(y);}
  auto y=box(x,o,d);
  for(int i=0;i<N;++i)slack=std::min({slack,down(x.a[i]-y.a[i]),down(x.b[i]-y.b[i])});
  zm=std::max(zm,o);dm=std::max(dm,d);smin=std::min(smin,slack);
  if(slack<=0||o>=.19999||d>=.19999){std::cout<<"FAIL Y "<<yl+(yh-yl)*j/parts<<" ordinary "<<o<<" distinguished "<<d<<" slack "<<slack<<"\n";return 2;}
 }
 if(!std::isfinite(zm+dm+smin)||std::fetestexcept(FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW))return 3;
 std::cout<<std::setprecision(12)<<"PASS zeta_ordinary "<<zm<<" zeta_distinguished "<<dm<<" supersolution_slack "<<smin<<"\n";return 0;
}
