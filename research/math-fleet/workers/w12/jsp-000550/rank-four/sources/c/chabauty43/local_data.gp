\\ Run after the field, elliptic-model and signed-generator source files.
prime43=449; prec43=24;
ev43(z,root)=subst(lift(z),x,root)+O(prime43^prec43);
digit43(z)={if(padicprec(z,prime43)<1,error("insufficient precision"));return(lift(Mod(z,prime43)))};
logdigit43(ec,pt,nn)={
  my(q=ellmul(ec,pt,nn));
  if(#q==1,return(0));
  my(z=-q[1]/q[2]); if(valuation(z,prime43)<1,error("point outside formal group"));
  return(digit43(z/(prime43*nn)));
};
row43(i,pt,finite,ee,nn,eta,cap,lp,lh)={
  my(xx,yy,dir,slope,baseline,xxr,yyr,r,inf=prime43);
  if(!finite,
    xxr=-1;yyr=-1;dir=eta;slope=0;baseline=0,
    xx=pt[1];yy=pt[2];xxr=digit43(xx);yyr=digit43(yy);
    baseline=logdigit43(ee,pt,nn);
    if(xxr==0,
      dir=xx/(eta*xx+cap);slope=2*yy*cap/(eta*xx+cap)^2,
      dir=eta+cap/xx;slope=-2*yy*cap/xx^2));
  r=if(finite && xxr==0,inf,digit43(dir));
  my(base=digit43((dir-if(r==inf,0,r))/prime43)-digit43(slope)*baseline);
  print("ROW ",[i,r,xxr,yyr,base%prime43,(digit43(slope)*lp)%prime43,(digit43(slope)*lh)%prime43]);
};
emit43()={
  my(roots=polrootspadic(red[1],prime43,prec43));
  if(#roots!=6,error("prime does not split completely"));
  for(i=1,6,
    my(rr=roots[i],a=ev43(E43.a2,rr),b=ev43(E43.a4,rr),c=ev43(E43.a6,rr),eta=ev43(theta43,rr),cap=ev43(d0*barh0,rr));
    my(ec=ellinit([0,a,0,b,c],prime43+O(prime43^prec43)),ecf=ellinit([0,digit43(a),0,digit43(b),digit43(c)],prime43));
    if(valuation(ec.disc,prime43)||valuation(cap,prime43),error("bad local coordinates"));
    my(nn=ellcard(ecf));if(nn%prime43==0,error("anomalous prime"));
    my(gen=vector(2,j,vector(2,h,ev43(p43[j][h],rr))),lp=logdigit43(ec,gen[1],nn),lh=logdigit43(ec,gen[2],nn));
    my(p6=ellsub(E43,ellmul(E43,p43[2],2),p43[1]),vv=concat([rr,eta,cap,a,b,c],concat(concat(gen[1],gen[2]),vector(2,j,ev43(p6[j],rr)))));
    print("EXACT ",[i,vector(#vv,j,lift(Mod(vv[j],prime43^4)))]);
    print("EMBED ",[i,digit43(rr),nn,lp,lh,digit43(eta),digit43(cap)]);
    row43(i,[0],0,ec,nn,eta,cap,lp,lh);
    for(xr=0,prime43-1,
      my(rhs=Mod(xr^3+digit43(a)*xr^2+digit43(b)*xr+digit43(c),prime43));
      if(!issquare(rhs),next);
      my(xx=xr+O(prime43^prec43),yy);
      if(rhs==0,
        for(j=1,6,xx-=((xx+a)*xx^2+b*xx+c)/(3*xx^2+2*a*xx+b));
        if(valuation((xx+a)*xx^2+b*xx+c,prime43)<12,error("two-torsion root"));
        row43(i,[xx,0],1,ec,nn,eta,cap,lp,lh),
        yy=sqrt((xx+a)*xx^2+b*xx+c);
        row43(i,[xx,yy],1,ec,nn,eta,cap,lp,lh);
        row43(i,[xx,-yy],1,ec,nn,eta,cap,lp,lh)));
  );
};
emit43();
