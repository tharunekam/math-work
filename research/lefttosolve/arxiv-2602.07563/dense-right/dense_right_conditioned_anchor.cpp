#include <bits/stdc++.h>
namespace canonical {
#define main replaced_canonical_main
#include "dense_right_pole_pressure_shoot.cpp"
#undef main
}
namespace updated {
#define main replaced_updated_main
#include "dense_right_conditioned_shoot.cpp"
#undef main
}
int main(){
 if(std::fegetround()!=FE_TONEAREST)return 3;
 std::feclearexcept(FE_ALL_EXCEPT);
 try{
  const double t=27./32;
  auto oldV=canonical::param(t-.5/8192,2./8192);
  auto newV=updated::param(t+.5/16384,2./16384);
  canonical::Mesh a;updated::Mesh b;
  auto p=canonical::standalone(4096,oldV,a);
  auto q=updated::standalone(4096,newV,b);
  updated::D o(oldV.z,oldV.r),s=updated::param(t,0.);
  updated::Proof old{p.f0,p.inner,p.outer,p.drift,p.minE,p.minY,p.maxB,p.lip,p.anchor,p.sens0};
  double margin=std::max(updated::link(old,o,q,newV,s),updated::link(q,newV,old,o,s));
  if(!std::isfinite(margin)||std::fetestexcept(FE_INVALID|FE_OVERFLOW|FE_DIVBYZERO))return 3;
  std::cout<<std::setprecision(12)<<"Prior anchored endpoint 27/32, joined weight-100 continuation, margin "<<margin<<"\n";
  return margin>0?0:2;
 }catch(const std::exception&e){std::cerr<<e.what()<<"\n";return 2;}
}
