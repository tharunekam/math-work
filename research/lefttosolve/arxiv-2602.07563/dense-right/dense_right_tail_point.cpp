#define main pressure_checker_main
#include "dense_right_pressure_cert.cpp"
#undef main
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

#include "dense_right_tail_two_bin.hpp"
struct TailProfile{D v,T;double hstar;vector<D>beta;};
TailProfile obtain(D v){
 Verified prev;
 const int links=128;
 // Connect horizontally from the known physical pressure on the left half disk.
 if(v.z.real()<=0 || std::abs(v.z.imag())>=2)throw std::runtime_error("invalid pressure anchor");
 auto linked=[&](const Verified& a,const Verified& b){
  for(int i=0;i<N;++i){
   double d=up((D(a.trial.q[i])-D(b.trial.q[i])).ub()+a.inner[i]);
   if(up(d/b.trial.wt[i])>=b.radius)throw std::runtime_error("pressure branch glue");
  }
 };
 for(int j=0;j<links;++j){
  D mid=safe(Z(v.z.real()*(j+.5)/links,v.z.imag()),up(v.z.real()/(2*links)));
  auto c=verify(mid,select_trial(mid.z,prev.trial.q),4.);
  if(!j){
   for(int i=0;i<N;++i)if(up(mag(c.trial.q[i])+c.inner[i])>=4)throw std::runtime_error("left global branch anchor");
  }else linked(prev,c);
  prev=std::move(c);
 }
 auto t=select_trial(v.z,prev.trial.q);auto cert=verify(v,t);
 linked(cert,prev);
 auto q=cert.trial;
 // Use the guaranteed inner radii individually.
 for(int i=0;i<N;++i)q.wt[i]=cert.inner[i];
 auto c=enclose(v,q,1.); D T,AB,f0; vector<D>beta(N);
 for(int i=0;i<N;++i){
  D x=1.-xx[i], y=x+wx[i]*D(q.q[i],q.wt[i]);
  D E=xx[i]*c.d[i]; beta[i]=.5/(c.Y[i]*E);
  T=T+dr*beta[i]; f0=f0+dx/c.Y[i];
  AB=AB+dr*(1.-2.*x)*(1.-2.*y)*beta[i];
 }
 return {v,T,down(-T.ru()-loghi((1.-v*f0).ub())-.5*AB.ru()),beta};
}
int main(int argc,char** argv){
 if(argc!=8 || std::fegetround()!=FE_TONEAREST)return 3;
 int nodes=std::atoi(argv[1]);if(nodes<2 || (nodes&(nodes-1)))return 3;
 grid(nodes);dr=1./nodes;
 double re=std::atof(argv[2]),im=std::atof(argv[3]),radius=std::atof(argv[4]);
 double lo=std::atof(argv[5]),hi=std::atof(argv[6]);int n=std::atoi(argv[7]);
 if(radius<0||lo<=0||lo>=hi||n<=0)return 3;
 std::feclearexcept(FE_ALL_EXCEPT);
 try{
  auto p=obtain(safe(Z(re,im),radius));
  std::cout<<"H* lower "<<p.hstar<<" T "<<p.T.z<<" +- "<<p.T.r<<"\n";
  double gap=100.;
  for(int i=0;i<n;++i){
   D z=ball(down(lo+(hi-lo)*i/n),up(lo+(hi-lo)*(i+1)/n));
   auto g=right_two_bin_margin(p,z);
   std::cout<<std::setprecision(10)<<"shell "<<i<<" margin "<<g<<"\n"<<std::flush;
   if(!std::isfinite(g)||g<=0)return 2;gap=min(gap,g);
  }
  if(std::fetestexcept(FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW))return 3;
  std::cout<<"PASS min "<<gap<<" H* lower "<<p.hstar<<"\n";return 0;
 }catch(const std::exception&e){std::cout<<e.what()<<"\n";return 2;}
}
