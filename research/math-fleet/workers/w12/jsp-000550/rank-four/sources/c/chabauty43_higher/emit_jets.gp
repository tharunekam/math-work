pJ=449; degJ=24;
Jres(z,n)={if(padicprec(z,pJ)<n,error("insufficient residue precision"));return(lift(Mod(z,pJ^n)))};
Jev(z,rr)=subst(lift(z),x,rr)+O(pJ^degJ);
Jlog(ec,P,nn)={
 my(R=ellmul(ec,P,nn)); if(#R==1,return(0));
 my(z=-R[1]/R[2]);if(valuation(z,pJ)<1,error("bad formal parameter"));
 return(Jres(z/(pJ*nn),2));
}
Jrow(i,pt,ec,nn,eta,cap)={
 my(r,phi,di,dii,mu,xr,yr);
 if(#pt==1,
   phi=eta;di=0;dii=cap;mu=0;xr=-1;yr=-1;r=Jres(eta,1),
   my(xx=pt[1],yy=pt[2],fp=3*xx^2+2*ec.a2*xx+ec.a4);
   xr=Jres(xx,1);yr=Jres(yy,1);mu=if(yr==0,0,Jlog(ec,pt,nn));
   if(xr,
     phi=eta+cap/xx;di=-2*yy*cap/xx^2;dii=-cap*fp/xx^2+4*cap*yy^2/xx^3;r=Jres(phi,1),
     my(de=eta*xx+cap);phi=xx/de;di=2*yy*cap/de^2;dii=cap*fp/de^2-4*eta*cap*yy^2/de^3;r=pJ));
 my(c=Jres((phi-if(r==pJ,0,r))/pJ,2));
 print("JET ",[i,r,xr,yr,c,Jres(di,2),Jres(dii,1),mu]);
}
Jrun()={
 my(roots=polrootspadic(red[1],pJ,degJ));
 for(i=1,6,my(rr=roots[i],eta=Jev(theta43,rr),cap=Jev(d0*barh0,rr),aa=vector(5,j,Jev(E43[j],rr)),ec=ellinit(aa,pJ+O(pJ^degJ)),ef=ellinit(vector(5,j,Jres(aa[j],1)),pJ),nn=ellcard(ef));
   if(nn%pJ==0||valuation(ec.disc,pJ)||valuation(cap,pJ),error("inadmissible place"));
   my(pts=vector(#rankpts43,k,vector(2,j,Jev(rankpts43[k][j],rr))),q6=ellsub(ec,ellmul(ec,pts[2],2),pts[1]));
   my(mu=vector(#pts,k,Jlog(ec,pts[k],nn)));
   print("LOG ",[i,Jres(rr,1),nn,mu]);
   print("CONTROL ",[i,vector(2,j,Jres(pts[1][j],1)),vector(2,j,Jres(q6[j],1))]);
   Jrow(i,[0],ec,nn,eta,cap);
   for(xr=0,pJ-1,my(xx=xr+O(pJ^degJ),v=(xx+aa[2])*xx^2+aa[4]*xx+aa[5],v0=Mod(Jres(v,1),pJ));
     if(!issquare(v0),next);
     if(v0==0,
       for(h=1,6,xx-=((xx+aa[2])*xx^2+aa[4]*xx+aa[5])/(3*xx^2+2*aa[2]*xx+aa[4]));
       if(valuation((xx+aa[2])*xx^2+aa[4]*xx+aa[5],pJ)<12,error("two-torsion lift"));
       Jrow(i,[xx,0],ec,nn,eta,cap),
       my(yy=sqrt(v));Jrow(i,[xx,yy],ec,nn,eta,cap);Jrow(i,[xx,-yy],ec,nn,eta,cap))));
}
Jrun();
