// y-derivative, at fixed sigma and coupling, of the scaled field and slope.
struct CGDer {vector<D> field;D slope;};
CGDer cgdiff(D y,D sig,D lam,const CGProof&pr,const CGField<D>& f,const vector<Z>&trial,double radius){
 D eta=.5*(1.+sig)*lam,q=.5/(1.+.5*sig),eh=xexp(-y),partial=ball(0.,dr);
 vector<D> x(N),e(N),B(N),b(N),Ld(N),Rd(N),LSd(N),Vd(N),pd(N),Pdot(N);
 for(int i=0;i<N;++i){x[i]=ball(i*dr,(i+1)*dr);e[i]=xexp(-x[i]*y);
  B[i]=D(pr.t.B[i],up(pr.actual*pr.t.w[i]));b[i]=D(trial[i],up(radius*pr.t.w[i]));}
 for(int i=0;i<N;++i){int j=N-1-i;Ld[i]=-eta*e[i]*f.L[i]*(b[j]-x[i]*B[j]);
  LSd[i]=-eta*f.L[i]*b[j]+x[i]*(f.LS[i]+eta*B[j]*f.L[i]);}
 D dDel=-(1.-q),pref=0.,prefD=0.;
 for(int i=0;i<N;++i){int j=N-1-i;Rd[i]=Ld[j];
  Vd[i]=x[i]*e[i]+(1.-y)*eh*(pref+partial*f.RS[i])+y*eh*(prefD+partial*LSd[j]);
  pref=pref+dr*f.RS[i];prefD=prefD+dr*LSd[j];
  D q0=f.LS[i]*(f.V[i]+1.-e[i])+q*(f.L[i]*f.R[i]-1.);
  D qd=LSd[i]*(f.V[i]+1.-e[i])+f.LS[i]*(Vd[i]+x[i]*e[i])+q*(Ld[i]*f.R[i]+f.L[i]*Rd[i]);
  dDel=dDel+dr*(q0+y*qd);
 }
 D dZ=eh*(dDel-f.Delta);
 for(int i=0;i<N;++i){pd[i]=(Ld[i]*(f.V[i]+q*e[i]*f.R[i])+
 f.L[i]*(Vd[i]+q*e[i]*(Rd[i]-x[i]*f.R[i]))-f.p[i]*dZ)/f.Z0;}
 auto Kpd=Kdisk(pd,y),K2pd=Kdisk(Kpd,y),K3p=Kdisk(f.newB,y);
 vector<D> out(N);for(int i=0;i<N;++i){
  Pdot[i]=Kpd[i]+(f.P[i]-f.newB[i])/y;
  out[i]=K2pd[i]+(2./y)*(f.newB[i]-K3p[i]);}
 D S=q*(Ld[0]-f.L[0]*dZ/f.Z0)/f.Z0;
 for(int i=0;i<N;++i){int j=N-1-i;D h0=1.-q-eta*q*e[j]*f.P[i];
  D h1=-eta*q*e[j]*(Pdot[i]-x[j]*f.P[i]);
  D q0=eta*f.P[j]*f.p[i]+f.L[i]*f.R[i]*h0/f.Z0;
  D q1=eta*(Pdot[j]*f.p[i]+f.P[j]*pd[i])+
   ((Ld[i]*f.R[i]+f.L[i]*Rd[i])*h0+f.L[i]*f.R[i]*(h1-h0*dZ/f.Z0))/f.Z0;
  S=S+dr*(q0+y*q1);}
 return {out,S};
}
D cgderivative(D y,D sig,D lam,const CGProof&pr){
 auto f=cgvalue(y,sig,lam,pr.t,pr.actual);const double h=.00001;
 auto plus=cgtrial(y.z+h,sig.z,lam.z),minus=cgtrial(y.z-h,sig.z,lam.z);
 vector<Z> t(N);for(int i=0;i<N;++i)t[i]=(plus.B[i]-minus.B[i])/(2*h);
 auto raw=cgdiff(y,sig,lam,pr,f,t,0.);double err=0.;
 for(int i=0;i<N;++i)err=max(err,up((raw.field[i]-D(t[i])).ub()/pr.t.w[i]));
 err=up(err/down(1.-pr.Lip));
 return cgdiff(y,sig,lam,pr,f,t,err).slope;
}
