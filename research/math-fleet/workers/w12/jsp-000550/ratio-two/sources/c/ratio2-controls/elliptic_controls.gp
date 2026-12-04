\\ Load classes.gp, pair.gp, then known_controls.gp before this file.
ellcontrols2=vector(2,i,List()); names2=vector(2,i,List());
oppositebase2(dat)={
 my(g=dat[3],q=dat[4],b=polcoef(g,3),c=polcoef(g,2),d=polcoef(g,1),xx=d^2/(4*q^2)-c);
 return([xx,(-d*xx-2*q^2*b)/(2*q)]);
}
{
for(k=1,2,my(dat=qtwo[k],ec=dat[5],q=dat[4],anchor=oppositebase2(dat),g=dat[3]);
 if(!ellisoncurve(ec,anchor)||invcurve2(dat,anchor)!=dat[1],error("missing finite base-fiber point"));
 listput(ellcontrols2[k],anchor);listput(names2[k],dat[1]/9);
 for(h=1,#controls2,my(row=controls2[h],p=row[1],d=row[2]);
  if(d==0,my(infs=nfroots(pairnf,x^2-polcoef(g,4)));print("INFINITY ",[if(k==1,4,7),#infs]);next);
  my(T=9*p/d,ws=nfroots(pairnf,x^2-subst(Vpair,x,T)/dat[2]));
  if(!#ws,next);if(#ws!=2,error("non-simple known ordinate"));
  if(T==dat[1],print("BASE ",[if(k==1,4,7),p,d,"infinity and opposite point"]);next);
  my(pp=tocurve2(dat,T,ws[1]),pm=tocurve2(dat,T,ws[2]));
  if(invcurve2(dat,pp)!=T||invcurve2(dat,pm)!=T||elladd(ec,pp,pm)!=anchor,error("inverse or involution failed"));
  listput(ellcontrols2[k],pp);listput(names2[k],p/d);
  print("PAIR CONTROL ",[if(k==1,4,7),p,d])));
}
