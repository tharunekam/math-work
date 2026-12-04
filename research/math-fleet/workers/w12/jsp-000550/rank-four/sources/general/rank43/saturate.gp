p43=vector(2,i,my(u0=27*[18/17,6][i],w0=nfroots(bn,zz^2-ab4(u0,1)/d0)[1]);[d0*barh0/(u0-theta43),d0^2*barh0*w0/(u0-theta43)^2]);
xdouble=zz^4-2*E43.a4*zz^2-8*E43.a6*zz+E43.a4^2-4*E43.a2*E43.a6;
dendouble=4*(zz^3+E43.a2*zz^2+E43.a4*zz+E43.a6);
half43(pt)={
  my(xs=nfroots(bn,xdouble-pt[1]*dendouble),ys,h);
  if(!#xs,return([]));if(#xs!=1,error("unexpected doubling fiber"));
  ys=nfroots(bn,zz^2-(xs[1]^3+E43.a2*xs[1]^2+E43.a4*xs[1]+E43.a6));
  for(i=1,#ys,h=[xs[1],ys[i]];if(ellmul(E43,h,2)==pt,return(h)));
  return([]);
}
m43=elladd(E43,p43[1],p43[2]);halfpt=half43(m43);
print("half(P+Q) exists ",#halfpt!=0);
if(#halfpt,p43[2]=halfpt;print("rank test now applies to P and (P+Q)/2"));
for(i=-15,15,if(ellmul(E43,p43[1],i)==p43[2],print("relation ",i," times P equals second basis point")));
