#define MELLIN_ROOT_AS_LIBRARY
#include "dense_right_tail_mellin_root_tight.cpp"
int main(){
 if(std::fegetround()!=FE_TONEAREST)return 3;N=1024;dr=1./N;
 std::feclearexcept(FE_ALL_EXCEPT);
 try{
  FR prev;for(int i=0;i<32;++i){auto c=fverify(yc,sig,ball(i/32.,(i+1)/32.),2.4);if(i)link(prev,c);prev=std::move(c);}
  auto mid=fverify(yc,sig,D(1.),2.);link(mid,prev);
  std::cout<<std::setprecision(12)<<"anchor link "<<min_glue<<" fails "<<failures<<"\n";
  if(std::fetestexcept(FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW)||!std::isfinite(min_glue))return 3;return failures?2:0;
 }catch(const std::exception&e){std::cout<<e.what()<<"\n";return 2;}
}
