ff(z)=z^7-14*z^5+49*z^3-36*z;
D(z,j)={my(P=ff('Z));for(i=1,j,P=deriv(P,'Z));return(subst(P,'Z,z));}
testflex(a,b,p)={
 my(r=Mod(b,p)/a,B=ff(x)-r*ff(y),Hu=D(y,1),Hv=D(x,1),R=0);
 if(poldegree(gcd(Hv*Mod(1,p),D(x,2)*Mod(1,p)))>0,return(0));
 for(j=2,6,
  my(H=D(x,j)*(r*Hu)^j-r*D(y,j)*Hv^j);
  R=gcd(R,polresultant(B,H,x));
  if(poldegree(R,y)<=0,return(1)));
 return(0)
}
squarecube(a,b)={
 my(r=b/a,s=Mod(u,u^7-r),F=ff(s*x+t)-r*ff(x),lc=polcoef(F,6,x),m=F/lc);
 for(d=2,3,
  my(h=6/d,Q=x^h);
  for(j=1,h,Q+=polcoef(m-Q^d,6-j,x)/d*x^(h-j));
  my(R=0);for(j=0,5-h,R=gcd(R,numerator(polcoef(m-Q^d,j,x))));
  R=Pol(R,t);if(R==0,error("all intercepts qualify"));
  while(polcoef(R,0,t)==0,R=R/t);if(poldegree(R,t)>0,error("residual multiple fiber ",[a,b,d,R])));
 return(1)
}
crit=polresultant(ff(x)-y,D(x,1),x);
allp(a,b)={if(!squarecube(a,b),error("square or cube"));forprime(p=11,103,if((a*b)%p,my(r=Mod(b,p)/a);if(poldegree(gcd(crit*Mod(1,p),subst(crit,y,r*y)),y)==0&&testflex(a,b,p),print("RAMIFICATION ",[a,b,p]);return())));error("no smooth reduction",a,b);}
for(a=1,7,for(b=a+1,60,if(60%(a*b)==0&&gcd(a,b)==1,allp(a,b))));
