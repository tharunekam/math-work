// Include after the guarded primitives of dense_left_outer_cert.cpp.
// ProfileLike supplies v,T,hstar,beta. It may use either pressure verifier.
#pragma once
template<class ProfileLike> struct TwoBinTail {
 const ProfileLike& profile;
 int split;
 D scale,partial,tauEnd;
 vector<D> b,tau,local;
 double gap;
 int leaves;
 TwoBinTail(const ProfileLike& p,D z):profile(p),split(3*N/8),scale(z),partial(ball(0,dr)),b(N),tau(N),local(N),gap(100.),leaves(0){
  if(N<8 || N%8)throw std::runtime_error("two-bin even grid");
  D r=0.,t=0.;
  for(int i=0;i<N;++i){
   if(i==split)r=0.;
   b[i]=z*p.beta[i];
   D inc=partial*b[i];tau[i]=t+inc;local[i]=r+inc;
   t=t+dr*b[i];r=r+dr*b[i];
  }
  tauEnd=t;
 }
 // The endpoint real entropy -p log p has continuous value zero at p=0.
 double entropy_term(double p)const{return p==0?0:up(-p*loglo(p));}
 double rate(double lo,double hi)const{
  D mass=ball(lo,hi),J0=1.;
  constexpr int dirs=4;
  const Z theta[dirs]={Z(1,0),Z(12,5),Z(4,3),Z(5,12)};
  const double norm2[dirs]={1.,169.,25.,169.};
  double xr[dirs]={},yi[dirs]={},linear=0.,rem=0.;
  bool signedBound=true;D K0=1.;
  double E=0., out=-(scale*profile.T).rl();
  const double mid=max(lo,min(.5,hi)); // maximizer of binary entropy on [lo,hi]
  out=up(out+up(entropy_term(mid)+entropy_term(1.-mid)));
  
  for(int j=0;j<2;++j){
   D p=j?1.-mass:mass, pBefore=j?mass:D(0.);
   // Since j=0,1 this expression can avoid a repeated copy of mass.
   D alpha=j?.5*mass:.5*(mass-1.);
   D Xhi=1.-.5*pBefore, Xlo=j?D(.5):1.-.5*mass;
   D xc=j?.75-.25*mass:1.-.25*mass;
   D m=xc/(xc-profile.v),H=J0-m,dt=0.;
   double older=0.,pairs=0.;
   for(int i=(j?split:0);i<(j?N:split);++i){
    D kernel=xexp(-(xc-profile.v)*local[i]);
    D J=m+H*kernel;
    double rho=min(((Xlo-profile.v)*b[i]).rl(),((Xhi-profile.v)*b[i]).rl());
    double den=down(1.+down(dr*rho));
    if(den<=0)throw std::runtime_error("two-bin step too large");
    double decay=up(1./den),part=max(1.,decay);
    double force=up(.25*max(0.,p.ru())*(b[i]*(1.-J)).ub());
    double Eu=up(part*up(E+dr*force));
    E=up(decay*E+part*dr*force);
    D rtime=safe(tau[i].z.real(),tau[i].r);
    double age=up(J.ub()+Eu);
    D K=K0*kernel;
    if(signedBound && K.lb()>0){
     D source=b[i]*(1.-J)/K,proj=D(std::conj(J.z),J.r)*K;
     double radius=up(.25*max(0.,p.ru()));
     double minproj=std::numeric_limits<double>::infinity();
     for(int a=0;a<dirs;++a){
      D g=D(std::conj(theta[a]))*source,d=D(theta[a])*proj;
      xr[a]=up(xr[a]+dr*radius*up(std::abs(g.z.real())+g.r)/norm2[a]);
      yi[a]=up(yi[a]+dr*radius*up(std::abs(g.z.imag())+g.r)/norm2[a]);
      double term=up(up(std::abs(d.z.real())+d.r)*xr[a]+up(std::abs(d.z.imag())+d.r)*yi[a]);
      minproj=min(minproj,term);
     }
     double rho0=((xc-profile.v)*b[i]).rl();
     double den0=down(1.+down(dr*rho0));
     if(den0<=0)throw std::runtime_error("two-bin reference step");
     double dec0=up(1./den0),part0=max(1.,dec0);
     double Lu=up(part0*up(linear+dr*force));
     linear=up(dec0*linear+part0*dr*force);
     double rr=up(radius*b[i].ub()*Lu);
     double Ru=up(part*up(rem+dr*rr));
     rem=up(decay*rem+part*dr*rr);
     double norm=J.ub();
     double a2=up(norm*norm+2*minproj+2*norm*Ru+Eu*Eu);
     age=min(age,up(std::sqrt(a2)));
    }else signedBound=false;
    double weight=up(dr*b[i].ub()*age*xexp(-alpha*rtime).ru());
    // older carries complete cells to the left; decay only across the CURRENT cell.
    double pairRate=(.5*p*safe(b[i].z.real(),b[i].r)).rl();
    double denPair=down(1.+down(dr*pairRate));
    if(denPair<=0)throw std::runtime_error("two-bin pair step");
    double decPair=up(1./denPair),partPair=max(1.,decPair);
    pairs=up(pairs+partPair*weight*up(weight+2.*older));
    older=up(decPair*older+partPair*weight);
    dt=dt+dr*b[i];
   }
   D kend=xexp(-(xc-profile.v)*dt);
   J0=m+H*kend; K0=K0*kend;
   // p is constrained nonnegative even if a guard has expanded its disk.
   const double logD=loghi(pairs);
   out=up(out+up(.5*max(0.,logD>=0?p.ru():p.rl())*logD));
  }
  return out;
 }
 bool cover(double lo,double hi,int depth,double reserve){
  double u=rate(lo,hi),g=down(profile.hstar-u);
  if(g>reserve){++leaves;gap=min(gap,g);return true;}
  if(depth==0){gap=min(gap,g);return false;}
  double mid=.5*(lo+hi);
  return cover(lo,mid,depth-1,reserve) && cover(mid,hi,depth-1,reserve);
 }
};
// Certificate on the full real mass segment, including empty bins.
// use tiny strict reserve only; it is incorporated in the returned signed margin.
template<class ProfileLike>
double right_two_bin_margin(const ProfileLike& p,D z,int depth=16,double reserve=1.e-5){
 TwoBinTail<ProfileLike> tail(p,z);
 if(!tail.cover(0.,1.,depth,reserve))return min(0.,tail.gap-reserve);
 return down(tail.gap-reserve);
}
