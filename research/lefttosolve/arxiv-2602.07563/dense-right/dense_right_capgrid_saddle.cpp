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
struct Spec {D rho,unit,sig;};
Spec spectrum(D h){
 D rho=(h-D(1.3))*xexp(-h); // 1.3 is an arbitrary fixed binary64 parameter.
 D a=.75*rho;
 if(a.ub()>.02)throw std::runtime_error("frequency domain");
 // sqrt(1-a²)=1-a²/2+O(a^4), |O|<=a^4 on |a|<=.02.
 D im=1.-.5*a*a;im=safe(im.z,up(im.r+up(sq(sq(a.ub())))));
 D unit=-a+D(Z(0,1))*im;return {rho,unit,rho*unit};
}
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
Z centre(double h){
 double rh=(h-1.3)*std::exp(-h);Z unit(-.75*rh,std::sqrt(1.-.5625*rh*rh)),sig=rh*unit;
 Z y=Z(h,-1.57-2./h);
 for(int k=0;k<7;++k)y=h+std::log(slope_trial(y,sig)/((h-1.3)*unit));return y;
}
struct Res {double root,curv,ray,left,tail;};
Res box(double low,double high,bool debug){
 D h=ball(low,high);auto sp=spectrum(h);Z ctr=centre((low+high)*.5);D yc(ctr);
 D unit=sp.unit;D b=(h-1.3)*unit*xexp(yc-h);
 auto at=anchored(yc,sp.sig);double defect=(at.slope-b).ub();
 double ga=.125,ss=.18,rcrit=.035;
 D neighbourhood=safe(ctr,ss);
 auto ne=anchored(neighbourhood,sp.sig);
 D der=cgderivative(neighbourhood,sp.sig,D(1.),ne);
 double emax=der.r,sDev=(der-1.).ub(),Ms=der.ub();
 double smallChange=up(Ms*rcrit);
 double rootgap=down(b.lb()*rcrit*(1.-rcrit)-smallChange-defect);
 // f''/sigma = e^-w (S-S')/b, compare with 1-1/b.
 double variation=up((sDev+defect+Ms*ss)/b.lb());
 double expErr=up(ss/down(1.-ss));
 D ref=1.-1./b, g(Z(1,-1));
 double dclose=up(variation/down(1.-ss)+expErr*ref.ub());
 // Forward and backward chords to +-g*ga; angular error <=asin(rcrit/(sqrt(2)ga)).
 double angleRatio=up(rcrit/down(std::sqrt(2.)*ga));
 D expected=g*g*unit*ref;
 double margin=down(expected.rl()/2.-dclose-2.*angleRatio*ref.ub()); // normalized by |g|²=2
 if(debug)std::cout<<"der "<<der.z<<" +- "<<der.r<<" ctr "<<ctr<<" b "<<b.z<<" +- "<<b.r<<" slope "<<at.slope.z<<" +- "<<at.slope.r<<" mismatch "<<defect<<" Cauchy "<<emax<<" dSerr "<<sDev<<" ro "<<rootgap<<" curvature "<<margin<<"\n";
 if(rootgap<=0||margin<=0)throw std::runtime_error("central descent");
 if(h.rl()<5.99||h.ru()>12.01||sp.sig.ub()>=.011)throw std::runtime_error("wedge");
 double shift=up(rcrit*(up(defect+smallChange)/down(b.lb()*(1.-rcrit))+up(rcrit/(1.-rcrit))));
 double peak=down((xexp(h-yc)*at.free/(h-1.3)-unit*yc).rl()-shift);
 double entry=ctr.real()+ctr.imag();
 if(down(entry)<=4.||up(std::abs(ctr.imag())+ss)>=down(2.+1.125*(ctr.real()-ss-4.)))throw std::runtime_error("wedge entry");
 D q=.5/(1.+.5*sp.sig);
 D L=safe(entry,guard*(1+mag(ctr)));
 double initial=(.75*sp.rho*L-(1.+(1.-q.ub())*L)*xexp(h-L)/(h-1.3)).ru();
 if(debug)std::cout<<"peak "<<peak<<" initial "<<initial<<" L "<<entry<<"\n";
 if(peak<=initial)throw std::runtime_error("initial action");
 double ray=100.;int calls=0;
 auto raycheck=[&](auto&& self,double lo,double hi,bool incoming,int depth)->void{
   D x=ball(lo,hi); D y=yc+g*x;double m=-1.;
   if(x.r<=.44){
    try {
     auto field=anchored(y,sp.sig);++calls;
     D directional=g*(xexp(h-y)*field.slope/(h-1.3)-unit);
     m=incoming?directional.rl():down(-directional.ru());
    }catch(const std::exception&){}
   }
   if(m>0){ray=min(ray,m);return;}
   if(depth>=13){std::cerr<<"ray ["<<lo<<","<<hi<<"] "<<m<<"\n";throw std::runtime_error("ray sign");}
   double mid=(lo+hi)*.5;
   self(self,lo,mid,incoming,depth+1);self(self,mid,hi,incoming,depth+1);
 };
 raycheck(raycheck,down(ctr.imag()),-ga,true,0);
 double last=max(3.,up(24.-ctr.real()));
 raycheck(raycheck,ga,last,false,0);
 // For x>=last, |S|<=1.02|y|+7, with the independent Mellin asymptotic.
 D yl=yc+g*last;
 double tailslope=down((g*unit).rl()-up((g.ub()*xexp(h-realpart(yl)).ub()*(1.02*yl.ub()+7.))/(h-1.3).rl()));
 if(debug)std::cout<<"ray "<<ray<<" calls "<<calls<<" tail "<<tailslope<<"\n";
 if(tailslope<=0)throw std::runtime_error("tail growth");
 return {rootgap,margin,ray,down(peak-initial),tailslope};
}
int main(int argc,char**argv){
 if(argc!=5||std::fegetround()!=FE_TONEAREST)return 3;std::feclearexcept(FE_ALL_EXCEPT);
 N=std::atoi(argv[1]);if(N<64||(N&(N-1)))return 3;dr=1./N;
 int count=std::atoi(argv[4]);double lo=std::atof(argv[2]),hi=std::atof(argv[3]);if(count<1||hi<=lo)return 3;
 Res out{100.,100.,100.,100.,100.};
 try{for(int j=0;j<count;++j){double a=lo+(hi-lo)*j/count,b=lo+(hi-lo)*(j+1)/count;
  try{auto r=box(a,b,count==1);out={min(out.root,r.root),min(out.curv,r.curv),min(out.ray,r.ray),min(out.left,r.left),min(out.tail,r.tail)};}
  catch(...){std::cerr<<"Failed h-cell "<<a<<" "<<b<<"\n";throw;}
 }if(std::fetestexcept(FE_INVALID|FE_OVERFLOW|FE_DIVBYZERO))return 3;
 std::cout<<std::setprecision(12)<<"PASS N="<<N<<" h=["<<lo<<","<<hi<<"] cells="<<count<<" root="<<out.root<<" curvature="<<out.curv<<" ray="<<out.ray<<" initial="<<out.left<<" tail="<<out.tail<<"\n";return 0;
 }catch(const std::exception&e){std::cerr<<e.what()<<"\n";return 2;}
}
