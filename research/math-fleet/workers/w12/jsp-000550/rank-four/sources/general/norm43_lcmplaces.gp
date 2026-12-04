\\ Load field and controls; here t=y/x has x a unit at p=2,3.
lcmsat(t,dig,pp,tw,prs)={
  my(z=27*t,aa=ab2(z,1),bb=ab4(z,1),va,vb,sv,sb,ready=1);
  for(i=1,#prs,
    va=idealval(bn,aa,prs[i]);vb=idealval(bn,bb,prs[i]);
    sv=va+if(pp==2,2*prs[i].e,0)<prs[i].e*(dig+valuation(27,pp));
    sb=vb+if(pp==2,2*prs[i].e,0)<prs[i].e*(dig+valuation(27,pp));
    if(sv && !nfislocalpower(bn,prs[i],aa/tw,2),return(0));
    if(sb && !nfislocalpower(bn,prs[i],bb/tw,2),return(0));
    if(!sv && !sb,ready=0));
  if(ready,return(1)); if(dig>=24,error("LCM local depth"));
  for(i=0,pp-1,if(lcmsat(t+i*pp^dig,dig+1,pp,tw,prs),return(1)));
  return(0)
}
lcmtabs(pp,ex)={
  my(mm=pp^ex,dirs=List(),yp=vector(mm,i,List()),xi,prr);
  for(y=0,mm-1,if(if(pp==2,y%4==2,y%3==0),listput(yp[1+(3*fcenter(y))%mm],y)));
  for(x0=1,mm-1,if(x0%pp,xi=lift(Mod(x0,mm)^-1);prr=yp[1+(4*fcenter(x0))%mm];for(i=1,#prr,listput(dirs,(xi*prr[i])%mm))));
  return(Set(Vec(dirs)));
}
fcenter(h)=h*(h*h-1)*(h*h-4);
{
for(j=1,2,my(pp=[2,3][j],ex=[9,5][j],dirs=lcmtabs(pp,ex),prs=idealprimedec(bn,pp),ret=List());
for(i=1,#deltas43,if(sum(r=1,#dirs,lcmsat(dirs[r],ex,pp,deltas43[i],prs)),listput(ret,masks43[i])));
print("LCM ",[pp,ex,dirs,Vec(ret)]));
}
