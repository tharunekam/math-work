#define MELLIN_ROOT_AS_LIBRARY
#include "dense_right_tail_mellin_root_tight.cpp"
#undef main
int main(int argc,char**argv){
 if(argc!=3||std::fegetround()!=FE_TONEAREST)return 3;
 N=std::atoi(argv[1]);int div=std::atoi(argv[2]);dr=1./N;
 if(N<=0||(N&(N-1))||div<1||(div&(div-1)))return 3;
 std::feclearexcept(FE_ALL_EXCEPT);D g=Z(1.,-1.);double margin=100.;
 try{
  const auto center=fverify(yc,sig,D(1.),2.);
  for(int side:{-1,1}){
   FR prev=center;double end=side<0?-yc.z.imag():up(8.25-yc.z.real());
   for(double lo=0;lo<end;){
    double hi=min(end,lo+1./div);
    D dis=side<0?ball(down(-hi),up(-lo)):ball(down(lo),up(hi));
    auto p=fverify(yc+g*dis,sig,D(1.),2.);link(prev,p);
    if(lo>=.125){
     D slope=(p.slope-sig)*g;double value=side<0?slope.rl():-slope.ru();
     margin=min(margin,value);if(margin<=0)throw std::runtime_error("scalar derivative sign");
    }
    prev=std::move(p);lo=hi;
   }
   std::cout<<"ray "<<side<<" complete margin "<<margin<<" link "<<min_glue<<" fails "<<failures<<"\n"<<std::flush;
  }
  if(std::fetestexcept(FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW)||!std::isfinite(margin+min_glue))return 3;return failures?2:0;
 }catch(const std::exception&e){std::cout<<e.what()<<" links failed "<<failures<<" min "<<min_glue<<"\n";return 2;}
}
