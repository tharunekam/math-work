// Enclose the scaled slope residual on the boundary of a sub-wedge.
#define CAPGRID_FIELD_AS_LIBRARY
#include "dense_right_capgrid_field.cpp"
static bool overlaps(const CGProof &u,const CGProof &v){
 for(int i=0;i<N;i++) if(up((D(u.t.B[i])-v.t.B[i]).ub()+u.actual*u.t.w[i])>=down(v.R*v.t.w[i]))return false;
 return true;
}
int main(int argc,char**argv){
 if(argc!=3 || std::fegetround()!=FE_TONEAREST)return 3;
 N=std::atoi(argv[1]);int m=std::atoi(argv[2]);if(N<32||(N&(N-1))||m<1||(m&(m-1)))return 3;
 dr=1./N;std::feclearexcept(FE_ALL_EXCEPT);
 D sig=safe(Z(0,0),.00101);
 CGProof prev;bool anchored=false;double worst=0,where=0;
 auto push=[&](D y,D lam,bool test,double pos){
   auto c=cgverify(y,sig,lam);
   if(anchored&&!overlaps(prev,c))throw std::runtime_error("branch overlap");
   anchored=true; prev=c;
   if(test){
    // C(0) lies within .001 of -1.675, and |C'|<6, |B-1|<=.76|sigma|.
    double err=up((c.slope-y+1.675).ub()+.001+6*sig.ub()+.76*sig.ub()*y.ub());
    if(err>worst){worst=err;where=pos;}
   }
 };
 try{
  for(int i=0;i<32;i++)push(D(8.),ball(i/32.,(i+1)/32.),false,0.);
  for(int i=0;i<3*m;i++){D arg=ball(i/double(m),(i+1)/double(m));push(D(8.)+D(Z(0,1))*arg,D(1.),true,8.);}
  for(int i=0;i<16*m;i++){D s=ball(i/double(m),(i+1)/double(m));push(D(Z(8.,3.))+D(Z(1.,1.125))*s,D(1.),true,8.+i/double(m));}
  std::cout<<std::setprecision(14)<<"slope residual "<<worst<<" max at "<<where<<" sections "<<19*m<<" mesh "<<N<<"\n";
  return worst<.22 && !std::fetestexcept(FE_INVALID|FE_OVERFLOW|FE_DIVBYZERO)?0:2;
 }catch(const std::exception&e){std::cout<<e.what()<<" N "<<N<<" m "<<m<<" worst "<<worst<<" at "<<where<<"\n";return 3;}
}
