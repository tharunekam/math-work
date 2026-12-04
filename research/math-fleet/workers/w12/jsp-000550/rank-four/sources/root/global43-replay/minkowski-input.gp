pol18=y^18+23*y^16+143*y^14-279*y^12-4420*y^10-1524*y^8+56048*y^6+105968*y^4+47296*y^2+2880;
f9=sum(i=0,9,polcoef(pol18,2*i)*y^i);bf9=bnfinit(f9,1);
\\ Pi>3.14 and the exact discriminant bound this Minkowski constant rationally.
mink43=190000;
if(100*abs(bf9.disc)*(400/314)^6*(9!/9^9)^2>100*mink43^2,error("Minkowski bound too small"));
cnt=0;
{
forprime(p=2,mink43,my(ps=idealprimedec(bf9,p));for(i=1,#ps,if(p^ps[i].f<=mink43,
  my(rr=bnfisprincipal(bf9,ps[i]),rgen=rr[2]);
  if(#rr[1] || idealhnf(bf9,rgen)!=idealhnf(bf9,ps[i]),error("unproved principal ideal ",p,"/",i));cnt++));
  if(p%10000<70,print("prime ",p," verified ideals ",cnt)));
print("MINKOWSKI CERTIFIED ",mink43," principal ideals ",cnt);
}
