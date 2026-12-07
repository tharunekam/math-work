// Compare each physical enclosure with the identified pressure branch at the actual seam.
#define main original_shooting_main
#include "dense_right_pole_pressure_shoot.cpp"
#undef main
double both(const Proof& a,D va,const Proof& b,D vb,D seam){
 return max(link(a,va,b,vb,seam),link(b,vb,a,va,seam));
}
int main(){
 if(std::fegetround()!=FE_TONEAREST)return 3;
 std::feclearexcept(FE_ALL_EXCEPT);
 try{
  int d,j,n,div,bridges=0,count=0;double minimum=1.;
  Mesh oldm;D vo=param(1023.5/2048.,2./2048);Proof old=standalone(1024,vo,oldm);
  auto seamCheck=[&](const Proof& p,D v,D seam){
   double margin=both(old,vo,p,v,seam);
   if(margin<=0){
    for(int nmid:{2048,4096,8192}){
     Mesh pm;auto point=standalone(nmid,seam,pm);
     double a=both(old,vo,point,seam,seam),b=both(p,v,point,seam,seam);
     margin=max(margin,min(a,b));
     if(margin>0){++bridges;break;}
    }
   }
   if(!(margin>0))throw std::runtime_error("seam failed at "+std::to_string(seam.z.imag()));
   minimum=min(minimum,margin);return margin;
  };
  while(std::cin>>d>>j>>n>>div){
   double w=std::ldexp(1.,-d);
   D v=safe(Z(1.6,1.2*(1.-(j+.5)*w)),up(.6*w));
   D seam=safe(Z(1.6,1.2*(1.-j*w)),0.);
   Mesh m;Proof cur=standalone(n,v,m);seamCheck(cur,v,seam);
   old=cur;vo=v;++count;
  }
  if(!count)return 3;
  auto mirrored=old;mirrored.f0=std::conj(old.f0);mirrored.sens0=std::conj(old.sens0);
  D cv(std::conj(vo.z),vo.r);double axis=seamCheck(mirrored,cv,safe(Z(1.6,0.),0.));
  if(std::fetestexcept(FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW))return 3;
  std::cout<<std::setprecision(12)<<"PASS "<<count<<" spectral cells plus conjugate seam, "<<bridges
   <<" intermediate seam proofs, minimum margin "<<minimum<<", conjugate margin "<<axis<<"\n";return 0;
 }catch(const std::exception& e){std::cout<<e.what()<<"\n";return 2;}
}
