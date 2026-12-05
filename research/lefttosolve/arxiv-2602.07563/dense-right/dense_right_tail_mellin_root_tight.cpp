#define MELLIN_FIELD_AS_LIBRARY
#include "dense_right_tail_mellin_field_tight.cpp"
D sig=safe(Z(-.000075,.00999972),1.e-8);
D yc=Z(6.2007,-1.9282),der=Z(-.00037,-.00815);
int failures=0;double min_glue=100.;
void link(const FR&first,const FR& next){
 for(int i=0;i<N;++i){
  double av=up((D(first.t.a[i])-D(next.t.a[i])).ub()+first.ra[i])/next.t.wa[i];
  double bv=up((D(first.t.b[i])-D(next.t.b[i])).ub()+first.rb[i])/next.t.wb[i];
  double slack=down(next.rad-up(max(av,bv)));min_glue=min(min_glue,slack);
  if(slack<=0){++failures;return;}
 }
}
#ifndef MELLIN_ROOT_AS_LIBRARY
int main(int argc,char**argv){
 if(argc!=3||std::fegetround()!=FE_TONEAREST)return 3;N=std::atoi(argv[1]);int n=std::atoi(argv[2]);dr=1./N;
 if(N<=0||(N&(N-1))||n<1||(n&(n-1)))return 3;
 std::feclearexcept(FE_ALL_EXCEPT);const double R=.375; FR prev;double err=0.,local=0.,hlo=0.,hhi=0.;
 try{
  // Radial/angular and coupling subintervals share endpoints by construction;
  // use the actual complex disks for all local contractions.
  auto step=[&](D y,D l){
   auto s=fverify(y,sig,l,2.4);if(!prev.ra.empty())link(prev,s);prev=std::move(s);
  };
  for(int i=0;i<32;++i)step(yc,ball(i/32.,(i+1)/32.));
  // The first coupling box contains 0, where the normalized uncoupled solution is explicit.
  auto middle=fverify(yc,sig,D(1.),2.);link(middle,prev);
  local=(middle.slope-sig).ub();hlo=middle.hlo;hhi=middle.hhi;
  for(int i=0;i<32;++i)step(yc+ball(R*i/32,R*(i+1)/32),D(1.));
  for(int k=0;k<4;++k)for(int i=0;i<n;++i){
   double t=(i+.5)/n;Z ph((1.-t*t)/(1.+t*t),2*t/(1.+t*t));
   for(int j=0;j<k;++j)ph=Z(-ph.imag(),ph.real());
   D disp=safe(R*ph,R/n);
   step(yc+disp,D(1.));err=max(err,(prev.slope-sig-der*disp-D(Z(.000325,.00319))*disp*disp).ub());
  }
  std::cout<<std::setprecision(12)<<"error "<<err<<" central defect "<<local<<" link "<<min_glue<<" H "<<hlo<<" "<<hhi<<" fails "<<failures<<"\n";
  if(std::fetestexcept(FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW)||!std::isfinite(local+err+min_glue))return 3;
  return failures?2:0;
 }catch(const std::exception&e){std::cout<<e.what()<<" links failed "<<failures<<" min "<<min_glue<<"\n";return 2;}
}

#endif
