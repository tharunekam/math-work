#include <fstream>
#include <cstdint>
// Compare each physical enclosure with the identified pressure branch at the actual seam.
#define main original_shooting_main
#include "dense_right_pole_pressure_shoot.cpp"
#undef main
double both(const Proof& a,D va,const Proof& b,D vb,D seam){
 return max(link(a,va,b,vb,seam),link(b,vb,a,va,seam));
}
int main(int argc,char**argv){
 if(argc!=3)return 3;int choice=std::atoi(argv[1]);double endpoint=std::atof(argv[2]);
 if(choice<1||choice>5||!(endpoint>=.5&&endpoint<=.75))return 3;
 auto position=[&](double r,double w){
  if(choice==5){double u=11520./6121,y=4142./6121,e=576./337;return safe(Z(u+(e-u)*r,y),up(.5*(u-e)*w));}
  if(choice==1)return param(.5+.25*r,.5*w);
  double t=choice==2?5./8:(choice==3?9./16:11./16);
  double x=4.*t/(1.+t*t),y=2.*(1.-t*t)/(1.+t*t);
  return safe(Z(x,y*(1.-r)),up(.5*y*w));
 };
 if(std::fegetround()!=FE_TONEAREST)return 3;
 std::feclearexcept(FE_ALL_EXCEPT);
 try{
  int d,j,n,div,bridges=0,count=0;double minimum=1.;
  Mesh oldm;double t0=choice==1?.5:endpoint;
 int nj=t0<=23./32?1024:2048,scale=t0<=23./32?2048:4096;
 D vo=param(t0-.5/scale,2./scale);Proof old=standalone(nj,vo,oldm);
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
   D v=position((j+.5)*w,w);
   D seam=position(j*w,0.);
   Mesh m;Proof cur=standalone(n,v,m);seamCheck(cur,v,seam);
   old=cur;vo=v;++count;
  }
  if(!count)return 3;
  double axis=0.;
  if(choice==1){
   int nf=endpoint<=23./32?1024:2048,sf=endpoint<=23./32?2048:4096;Mesh endm;
   D endv=param(endpoint-.5/sf,2./sf);auto ps=standalone(nf,endv,endm);
   axis=seamCheck(ps,endv,param(endpoint,0.));
  }else if(choice==5){
   std::ifstream f("dense_right_chord_9_16.txt");
   if(!f)throw std::runtime_error("old chord covering data");
   constexpr std::int64_t den=6121LL*175,num=den-2071LL*337;
   bool found=false;while(f>>d>>j>>n>>div){
    double w=std::ldexp(1.,-d);const auto u=num*(std::int64_t(1)<<d);
    if(j*den<=u && u<=(j+1)*den){
     double vr=576./337,vi=350./337;auto ov=safe(Z(vr,vi*(1.-(j+.5)*w)),up(.5*vi*w));
     Mesh m;auto proof=standalone(n,ov,m);axis=seamCheck(proof,ov,position(1.,0.));found=true;break;
    }
   }
   if(!found)throw std::runtime_error("exact old chord intersection missing");
  }else{
   auto mirrored=old;mirrored.f0=std::conj(old.f0);mirrored.sens0=std::conj(old.sens0);
   D cv(std::conj(vo.z),vo.r);axis=seamCheck(mirrored,cv,position(1.,0.));
  }
  if(std::fetestexcept(FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW))return 3;
  std::cout<<std::setprecision(12)<<"PASS "<<count<<" spectral cells plus terminal seam, "<<bridges
   <<" intermediate seam proofs, minimum margin "<<minimum<<", terminal margin "<<axis<<"\n";return 0;
 }catch(const std::exception& e){std::cout<<e.what()<<"\n";return 2;}
}
