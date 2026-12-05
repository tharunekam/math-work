#include <bits/stdc++.h>
namespace shoot {
#define main unused_shooting_program
#include "dense_right_graded_shoot.cpp"
#undef main
}
namespace uniform {
#define main unused_uniform_program
#include "dense_right_conditioned_shoot.cpp"
#undef main
}
namespace disk {
#define main unused_physical_program
#include "dense_right_outer_cert.cpp"
#undef main
}
using disk::D;using disk::Z;using disk::up;using disk::down;
using disk::xexp;using disk::safe;using disk::ball;using disk::realpart;
D imagpart(D a){return safe(a.z.imag(),a.r);}
D cast(shoot::D a){return D(a.z,a.r);}
using Matrix=std::array<std::array<D,4>,4>;
using Trial=std::array<std::array<double,4>,4>;
struct Cell{double h;D beta,A,x,lam,g,aw;};
Matrix rhs(const Matrix& P,const Matrix& A,const Matrix& C,double debit){
 Matrix r=C;
 for(int i=0;i<4;i++)for(int j=i;j<4;j++){
  D v=r[i][j];
  for(int k=0;k<4;k++)v=v+A[k][i]*P[k][j]+P[i][k]*A[k][j];
  D si=P[i][1]+(i==2?-.5:0.),sj=P[j][1]+(j==2?-.5:0.);
  r[j][i]=r[i][j]=v+si*sj/D(.5-debit);
 }
 return r;
}
Matrix exact(const Trial&p){Matrix r{};for(int i=0;i<4;i++)for(int j=0;j<4;j++)r[i][j]=D(p[i][j]);return r;}
int main(int argc,char**argv){
 if(argc!=8||std::fegetround()!=FE_TONEAREST)return 3;
 std::feclearexcept(FE_ALL_EXCEPT);
 try{
  int n=std::atoi(argv[1]),d=std::atoi(argv[2]),index=std::atoi(argv[3]);bool cell=std::atoi(argv[4]);
  double penalty=std::atof(argv[5]),debit=std::atof(argv[6]);
  if(n<256||(n&(n-1))||d<64||(d&(d-1))||index<0||index>d||debit<0||debit>.25)return 3;
  auto v=shoot::param((index+.5*cell)/d,cell?2./d:0.);shoot::Mesh mesh;auto p=shoot::standalone(n,v,mesh);
  double t=(index+.5*cell)/d,link=0.;
  auto join=[&](const auto& old,const auto& b){
   shoot::Proof q{old.f0,old.inner,old.outer,old.drift,old.minE,old.minY,old.maxB,old.lip,old.anchor,old.sens0};
   shoot::D bb(b.z,b.r),s(v.z,0.);
   if(shoot::D(b.z-v.z).ub()>=b.r)throw std::runtime_error("pressure anchor containment");
   return std::max(shoot::link(q,bb,p,v,s),shoot::link(p,v,q,bb,s));
  };
  if(t<61./64){
   if(t<27./32)throw std::runtime_error("parameter below anchored span");
   int D=16384,k=int(t*D);auto b=uniform::param((k+.5)/D,2./D);
   uniform::Mesh m;auto old=uniform::standalone(4096,b,m);link=join(old,b);
  }else{
   int D=t<31./32?8192:t<125./128?16384:32768,nb=t<31./32?2048:4096;
   if(t>63./64)throw std::runtime_error("parameter above anchored span");
   int k=std::min(int(t*D),63*D/64-1);auto b=shoot::param((k+.5)/D,2./D);
   shoot::Mesh m;auto old=shoot::standalone(nb,b,m);link=join(old,b);
  }
  if(!(link>0))throw std::runtime_error("pressure branch link");
  shoot::Envelope raw;shoot::verify(mesh,v,p.inner,false,&raw);
  std::vector<Cell> cells;D vv=cast(v),prev=1.-1./(1.-vv);
  for(int i=0;i<n;i++){
   double left=2.*shoot::knot(i,n),right=2.*shoot::knot(i+1,n),h=right-left;
   D A=1.-ball(left,right),X=(1.+A)*.5,x=X-vv,ip=1./x,b=cast(raw.beta[i]);
   D m=X*ip,mr=.5*vv*ip*ip,part=ball(0.,h),damp=b*x,ep=xexp(-part*damp),ek=xexp(-h*damp);
   D J=m+ep*prev-part*ep*mr;prev=ek*prev-h*ep*mr;D ij=1./J;
   D ell=b*X*ij,g=.5*b*(ij-1.),aw=b*(X*ij-x);
   cells.push_back({h,b,A,x,ell,g,aw});
  }
  D rightZ=0.;Trial next{};next[1][1]=-penalty;next[0][1]=next[1][0]=std::atof(argv[7]);double maxRow=0.,maxNorm=0.;
  for(int i=n;i-->0;){
   const auto& f=cells[i];double h=f.h;D part=ball(0.,h),ep=xexp(-part*f.lam),ek=xexp(-h*f.lam);
   D Z=ep*rightZ+part*ep;rightZ=ek*rightZ+h*ep;
   Matrix A{},C{};
   A[2][0]=realpart(f.aw);A[3][0]=imagpart(f.aw);
   A[2][1]=realpart(f.g);A[3][1]=imagpart(f.g);
   A[2][2]=-realpart(f.lam);A[3][3]=A[2][2];A[2][3]=imagpart(f.lam);A[3][2]=-A[2][3];
   C[2][2]=-.5;C[3][3]=.5;C[1][1]=.5*realpart(f.beta);
   C[0][1]=C[1][0]=.5*realpart(Z*f.g-.5*f.beta*(1.-2.*f.A));
   D wr=-.5*Z*f.beta*f.x,hr=-.25*Z*f.beta;
   C[0][2]=C[2][0]=realpart(wr);C[0][3]=C[3][0]=-imagpart(wr);
   C[1][2]=C[2][1]=realpart(hr);C[1][3]=C[3][1]=-imagpart(hr);
   auto Fend=rhs(exact(next),A,C,debit);Trial mid{};
   for(int j=0;j<4;j++)for(int k=0;k<4;k++)mid[j][k]=next[j][k]+.5*h*Fend[j][k].z.real();
   auto F=rhs(exact(mid),A,C,debit);
   std::array<double,4> add{};Trial left{};bool valid=false;
   for(int it=0;it<18;it++){
    Matrix range{},slope{};
    for(int j=0;j<4;j++)for(int k=0;k<4;k++){
     left[j][k]=next[j][k]+h*(F[j][k].z.real()+(j==k?add[j]:0.));
     range[j][k]=ball(std::min(next[j][k],left[j][k]),std::max(next[j][k],left[j][k]));
     slope[j][k]=(D(left[j][k])-D(next[j][k]))/D(h);
    }
    auto full=rhs(range,A,C,debit);valid=true;
    for(int j=0;j<4;j++){
     double e=(full[j][j]-slope[j][j]).ru();
     for(int k=0;k<4;k++)if(k!=j)e=up(e+(full[j][k]-slope[j][k]).ub());
     if(e>=0){valid=false;add[j]+=1.2*e+1e-7;}
    }
    if(valid)break;
   }
   if(!valid)throw std::runtime_error("supersolution row failed at "+std::to_string(i));
   next=left;for(int j=0;j<4;j++){maxRow=std::max(maxRow,add[j]);for(int k=0;k<4;k++)maxNorm=std::max(maxNorm,std::abs(left[j][k]));}
   if(maxNorm>1.e10)throw std::runtime_error("quadratic blowup at "+std::to_string(i));
  }
  double gap=down(.5-next[0][0]);
  std::cout<<std::setprecision(12)<<"scalar gap "<<gap<<" density debit "<<debit<<" max correction "<<maxRow<<" max P "<<maxNorm<<" link "<<link<<"\n";
  if(!std::isfinite(gap+maxNorm)||std::fetestexcept(FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW))return 3;
  return gap>0?0:2;
 }catch(const std::exception& e){std::cout<<e.what()<<"\n";return 2;}
}
