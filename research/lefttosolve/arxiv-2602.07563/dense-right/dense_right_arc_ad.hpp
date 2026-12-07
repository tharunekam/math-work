Case centralAD(const Profile&p,D z){
 D v=p.v,partial=ball(0,dr);vector<D>J(N),K(N),L(N),kap(N),xx(N),Gs(N),Es(N),Ep(N),Zs(N),Zps(N);
 bool equilibrium=std::abs(v.z.imag())>0.8; Block prev={equilibrium?1.-1./(1.-v):D(0.),0.,0.};D VV;double c1=0,c2=0,extra=0,BL=0,BR=0,Derr=0;
 for(int i=0;i<N;++i){
  D X=1.-.5*ball(i*dr,(i+1)*dr), b=p.beta[i],g=b*(X-v);
  auto step=equilibrium?advance_eq:advance; auto in=step(prev,v,z,X,b,partial,partial);
  prev=step(prev,v,z,X,b,D(dr),partial);
  J[i]=(equilibrium?X/(X-v):D(1.))+in.h;K[i]=in.k;L[i]=in.l;xx[i]=X;kap[i]=z*b;Gs[i]=dr*g;Es[i]=xexp(-z*Gs[i]);Ep[i]=xexp(-z*partial*g);
  D invj=inv(J[i]);VV=VV+dr*(L[i]*invj-(K[i]*invj)*(K[i]*invj));
  D lam=kap[i]*X*invj, forcing=kap[i]*(invj-1.)*.5;
  double rhoL=lam.rl(); D A=1.-ball(i*dr,(i+1)*dr);
  double rhoR=down(rhoL+.5*min((-A*realpart(kap[i])).rl(),((1.-A)*realpart(kap[i])).rl()));
  double upper=(i+1)*dr,lower=i*dr,jj=std::min(.25,up(upper*(1.-lower)));
  double ell=attenuation(down(2.*rhoL)),er=attenuation(down(2.*rhoR)),elp=max(ell,1.),erp=max(er,1.);
  double source=up(jj*sq(forcing.ub())),bu=up(elp*(BL+dr*source)),bru=up(erp*(BR+dr*source));
  double rr=up(.25*jj*sq(kap[i].ub())*bu),du=up(erp*(Derr+dr*rr));
  BL=up(ell*BL+elp*dr*source);BR=up(er*BR+erp*dr*source);Derr=up(er*Derr+erp*dr*rr);
  c1=max(c1,up(.5*jj*max(0.,(kap[i]*invj).ru())));
  c2=up(c2+dr*jj*sq(lam.ub())*bu);
  extra=max(extra,up(std::sqrt(du)+.5*bru));
 }
 D zz=0.,zp=0.;double m=0;
 for(int i=N;i-->0;){
  D ij=inv(J[i]),g=p.beta[i]*(xx[i]-v),hh=partial*g;
  D zc=Ep[i]*zz+partial*Ep[i]*ij;D zpc=Ep[i]*(zp-hh*zz)+partial*Ep[i]*(-hh*ij-K[i]*ij*ij);
  D term=p.beta[i]*(xx[i]*ij*(1.-z*K[i]*ij)-(xx[i]-v)
   +.5*((1.-J[i]-z*K[i])*zc+z*(1.-J[i])*zpc)-.5*(2.*ball(i*dr,(i+1)*dr)-1.));
  double jj=std::min(.25,up(((i+1)*dr)*(1.-i*dr)));m=up(m+dr*jj*sq(abreal(term)));
  zp=Es[i]*(zp-Gs[i]*zz)+dr*Ep[i]*(-hh*ij-K[i]*ij*ij);zz=Es[i]*zz+dr*Ep[i]*ij;
 }
 return {VV.ru(),up(std::sqrt(m)),up(c1+std::sqrt(c2)+extra)};
}

