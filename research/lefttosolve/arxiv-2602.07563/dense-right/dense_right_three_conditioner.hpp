// Include in namespace physical, after the binary64 guarded disk primitives.
struct ThreeConditioner {
 const Profile& p;
 const std::vector<D>& dl; std::vector<D> Js;
 D scalar;
 int split,n;
 double h;
 struct AgeCell{D b,X,A,J,weight,part,pop,dens,F;double mix;};
 ThreeConditioner(const Profile& profile,const std::vector<D>& deriv,D z,int cut)
 :p(profile),dl(deriv),scalar(z),split(cut),n(p.beta.size()),h(1./n){
  D prev=1.-1./(1.-p.v),part=ball(0.,h);
  for(int i=0;i<n;++i){D X=1.-.5*ball(i*h,(i+1)*h),del=X-p.v,beta=p.beta[i],g=del*beta;
   D ep=xexp(-part*g),md=.5*p.v/(del*del);
   Js.push_back(X/del+ep*prev-part*ep*md);prev=xexp(-h*g)*prev-h*ep*md;
  }
 }
 static double entropy(double q,double length){
  return q==0?0:down(q*loglo(down(q/length)));
 }
 double rate(double ql,double qh,double sl,double sh)const{
  auto partial=ball(0.,h);D mass=ball(ql,qh),side=ball(sl,sh); D masses[]={mass,(1.-mass)*side,(1.-mass)*(1.-side)};D before[]={D(0.),mass,1.-masses[2]};int edges[]={0,n/4,5*n/8,n};
  D prev=0.;
  double lin=0.,full=0.,rem=0.,diag=0.,cross=0.,err[3]={},intH=0.,mix=0.;
  std::vector<AgeCell> cells(n);
  for(int i=0;i<n;++i){
   int j=i<edges[1]?0:(i<edges[2]?1:2);int nbin=edges[j+1]-edges[j],loc=i-edges[j];
   double length=nbin*h,fl=double(loc)/nbin,fh=double(loc+1)/nbin;
   D F=ball(down(fl),up(fh)),pop=masses[j],pBefore=before[j];D dens=pop/length;
   D A=1.-pBefore-pop*F,X=.5*(1.+A),del=X-p.v,b=scalar*p.beta[i];
   D damping=b*del,kpart=xexp(-partial*damping),kend=xexp(-h*damping);
   D dq=pop-length,A0=1.-ball(i*h,(i+1)*h),X0=.5*(1.+A0),dif=edges[j]*h-pBefore-dq*F;
   D j0=Js[i],ij0=inv(j0),beta=p.beta[i],ell=beta*X0*ij0;
   D ad=ell+beta*((scalar-1.)*(X0-p.v)+.5*scalar*dif);
   D srcR=beta*((scalar-1.)*(X0*ij0-(X0-p.v))+.5*scalar*dif*(ij0-1.));
   D epa=xexp(-partial*ad);
   D rc=epa*prev+partial*epa*srcR;prev=xexp(-h*ad)*prev+h*epa*srcR;
   D ratio=1.+rc,J=j0*ratio;
   D ij=inv(J),lambda=b*X*ij,g=.5*b*(ij-1.);
   double maxF=std::min(.25,up(fh*(1.-fl))),W=up(std::max(0.,pop.ru())*length*maxF);
   double lrate=down(2.*lambda.rl()),srate=down(lrate+min((-pop*(1.-F)*realpart(b)).rl(),(pop*F*realpart(b)).rl()));
   auto decay=[&](double r){double den=down(1.+down(h*r));if(den<=0)throw std::runtime_error("conditional attenuation");return up(1./den);};
   double lc=decay(lrate),fc=decay(srate),lp=max(1.,lc),fp=max(1.,fc);
   double src=up(W*sq(g.ub())),Lu=up(lp*(lin+h*src)),Bu=up(fp*(full+h*src));
   double dsrc=up(.25*W*sq(b.ub())*Lu),Du=up(fp*(rem+h*dsrc));
   lin=up(lc*lin+lp*h*src); full=up(fc*full+fp*h*src);rem=up(fc*rem+fp*h*dsrc);
   diag=max(diag,up(.5*W*max(0.,(b*ij).ru())));
   cross=up(cross+h*W*sq(lambda.ub())*Lu);err[j]=max(err[j],up(std::sqrt(Du)+.5*Bu));
   double logAge=loghi(ratio.ub());
   double m=logAge>0?max(0.,dens.ru()):max(0.,dens.rl());
   D slope=dq/length;
   D age0=beta*j0;
   D lb0=ball(loglo(age0.lb()),loghi(age0.ub()));
   D pair=beta*((scalar-1.)*A*(1.-A)+dif*(1.-A-A0));
   intH=up(intH+h*up((slope*lb0).ru()+m*logAge-.5*pair.rl()));
   cells[i]={b,X,A,J,D(W),kpart,pop,dens,F,0.};
  }
  double C=up(diag+std::sqrt(cross)+masses[0].ru()*err[0]+masses[1].ru()*err[1]+masses[2].ru()*err[2]);
  if(C>=1.)return 1.e8;
  D Z0=0.;
  for(int i=n;i-->0;){
   auto c=cells[i];auto b=c.b,X=c.X,A=c.A,ij=inv(c.J);
   D age=c.dens*ij,Z=c.part*Z0+partial*c.part*age;
   Z0=xexp(-h*b*(X-p.v))*Z0+h*c.part*age;
   D phi=dl[i]+b*(X*ij-(X-p.v))+.5*b*(1.-c.J)*Z-.5*b*(1.-2.*A);
   mix=up(mix+h*c.weight.ru()*sq(abreal(phi)));
  }
  double cut=.25,q0=max(ql,min(qh,cut)),s0=max(sl,min(sh,.5));
  double D0=down(entropy(q0,cut)+entropy(1.-q0,1.-cut));
  double D1=down(entropy(s0,.5)+entropy(1.-s0,.5));
  double Dmin=down(D0+(1.-qh)*max(0.,D1));
  return up(p.hstar-((scalar-1.)*p.T).rl()+loghi(scalar.ru())+intH-Dmin+mix/down(4.*down(1.-C)));
 }
};
