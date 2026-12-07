#define CAPGRID_FIELD_AS_LIBRARY
#include "dense_right_capgrid_field.cpp"
CGProof anchored(D y,D sig){
 auto fine=cgverify(y,sig,D(1.),2.);
 for(int ncell:{1,2,4,8,16}){
  bool valid=true;CGProof prev;
  try{for(int k=0;k<ncell;++k){
   auto c=cgverify(y,sig,ball(double(k)/ncell,double(k+1)/ncell),2.5);
   if(k){for(int i=0;i<N;++i)if(up((D(c.t.B[i])-D(prev.t.B[i])).ub()+prev.actual*prev.t.w[i])>=down(c.R*c.t.w[i])){valid=false;break;}}
   if(!valid)break;
   prev=std::move(c);
  }
  if(valid){for(int i=0;i<N;++i)if(up((D(fine.t.B[i])-D(prev.t.B[i])).ub()+fine.actual*fine.t.w[i])>=down(prev.R*prev.t.w[i])){valid=false;break;}}
  }catch(const std::exception&){valid=false;}
  if(valid)return fine;
 }
 throw std::runtime_error("coupling anchor");
}
#include "dense_right_capgrid_derivative.hpp"
Z slope_trial(Z y,Z s){
 auto t=cgtrial(y,s,1.);
 Z eta=.5*(1.+s),q=.5/(1.+.5*s),eh=std::exp(-y);vector<Z> e(N),L(N),ls(N),V(N),p(N);
 for(int i=0;i<N;++i){e[i]=std::exp(-y*((i+.5)*dr));Z a=-eta*t.B[N-1-i];L[i]=std::exp(a*e[i]);ls[i]=a*phi1z(a*e[i]);}
 Z del=-1.-(1.-q)*y,pref=0.;
 for(int i=0;i<N;++i){int j=N-1-i;V[i]=1.-e[i]+y*eh*(pref+.5*dr*ls[j]);pref+=dr*ls[j];
  del+=dr*y*(ls[i]*(V[i]+1.-e[i])+q*(L[i]*L[j]-1.));}
 Z den=1.+eh*del;for(int i=0;i<N;++i)p[i]=L[i]*(V[i]+q*e[i]*L[N-1-i])/den;
 auto P=Kcentre(p,y);Z S=q*L[0]/den;
 for(int i=0;i<N;++i){int j=N-1-i;S+=dr*y*(eta*P[j]*p[i]+L[i]*L[j]*(1.-q-eta*q*e[j]*P[i])/den);}return S;
}
static D rho(){return D(1.)/100.;}
static D angleunit(D a){return (1.-a*a+D(Z(0,2))*a)/(1.+a*a);}
static Z anglecentre(double a){
 Z unit=(1.-a*a+Z(0,2)*a)/(1.+a*a),sig=.01*unit,y(6.15,-1.2*std::arg(unit));
 for(int j=0;j<10;++j)y=std::log(slope_trial(y,sig)/sig);
 return y;
}
Z centre(double h){
 double rh=(h-1.3)*std::exp(-h);Z unit(-.75*rh,std::sqrt(1.-.5625*rh*rh)),sig=rh*unit;
 Z y=Z(h,-1.57-2./h);
 for(int k=0;k<7;++k)y=h+std::log(slope_trial(y,sig)/((h-1.3)*unit));return y;
}

int main(int argc,char** argv){
 if(argc!=1||std::fegetround()!=FE_TONEAREST)return 3;
 std::feclearexcept(FE_ALL_EXCEPT);N=512;dr=1./N;
 double ang=0,rad=0,in=0,out=0;int joins0=0,joins1=0;
 Z astart=anglecentre(.5/128.),aend=anglecentre(128.5/128.);
 ang=up((D(astart)-D(std::conj(astart))).ub());
 for(int j=1;j<129;j++)ang=std::max(ang,up((D(anglecentre((j+.5)/128.))-D(anglecentre((j-.5)/128.))).ub()));
 // Exact rational circle endpoint lies in [1,129/128] when rho=1/100.
 D r1=D(1.)/100.,r0=D(1.)/10000.;
 D ac2=(1.+.75*r1)/(1.-.75*r1);
 if(ac2.rl()<=1||ac2.ru()>=sq(129./128.))return 3;
 Z prev;for(int j=0;j<186;j++){
  double l=6.1875+j/32.,r=l+1./32.;D h=ball(l,r);Z c=centre((l+r)*.5);
  if(j)rad=std::max(rad,up((D(c)-D(prev)).ub()));prev=c;
  D rr=(h-1.3)*xexp(-h);
  if(rr.rl()<=r1.ru()&&r1.rl()<=rr.ru()){++joins1;out=std::max(out,(D(c)-D(aend)).ub());}
  if(rr.rl()<=r0.ru()&&r0.rl()<=rr.ru()){++joins0;
   D cy=safe(Z(11.43065,-1.57090),.0006);
   in=std::max(in,(D(c)-cy).ub());
  }
 }
 if(xexp(D(9.21030)).ru()>=10000.||xexp(D(9.21040)).rl()<=10000.||
      xexp(D(2.2202)).ru()>=9.2103||xexp(D(2.2204)).rl()<=9.2104)return 3;
 std::cout<<std::setprecision(12)<<"angle distance "<<ang<<" radial distance "<<rad<<" outer distance "<<out<<" inner offset "<<in<<" outer touched "<<joins1<<" inner touched "<<joins0<<"\n";
 return (ang+.036<.18 && rad+.036<.18 && out+.036<.18 && in+.036<.5 && joins0&&joins1 && !std::fetestexcept(FE_INVALID|FE_OVERFLOW|FE_DIVBYZERO))?0:2;
}
