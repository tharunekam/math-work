\\ Build the unordered-pair field from a reduced root polynomial, then factor the original monic sextic over it.
fieldNext(1,3);
rsix=redNext[1];
rsums=polresultant(subst(rsix,x,y),subst(rsix,x,x-y),y)/(64*subst(rsix,x,x/2));
if(!issquare(rsums,&pairpolraw)||poldegree(pairpolraw)!=15,error("incorrect pair resolvent"));
pairpoly=subst(polredbest(pairpolraw),x,y);
pairnf=nfinit(pairpoly);
facpair=nffactor(pairnf,polyNext);
if(matsize(facpair)!=[2,2]||poldegree(facpair[1,1])!=2||poldegree(facpair[2,1])!=4,error("wrong pair factorization"));
Qpair=facpair[1,1];Vpair=facpair[2,1];if(Qpair*Vpair!=polyNext,error("unverified pair factors"));
print("PAIR FIELD ",pairpoly," disc ",pairnf.disc," signature ",pairnf.sign);
print("PAIR FACTORS degrees ",[poldegree(Qpair),poldegree(Vpair)]);
quartNext(T0) = {
 my(de=subst(Qpair,x,T0),g=subst(Vpair,x,x+T0)/de,rt,sq=polcoef(g,0),aa=polcoef(g,4),bb=polcoef(g,3),cc=polcoef(g,2),dd=polcoef(g,1),ctrl,sr);
 if(!issquare(subst(polyNext,x,T0),&sr),error("control not on discriminant curve"));rt=sr/de;if(rt^2!=sq,error("wrong base ordinate"));
 my(ec=ellinit([0,cc,0,bb*dd-4*sq*aa,sq*bb^2+aa*dd^2-4*sq*aa*cc],pairnf));
 return([T0,de,g,rt,ec]);
}
datNext=quartNext(9);
onNext(dat,T,w) = {
 my(z=T-dat[1],g=dat[3],q=dat[4],aa=polcoef(g,4),bb=polcoef(g,3),dd=polcoef(g,1),xx,yy);
 if(!z,error("base fiber handled separately"));if(w^2!=subst(g,x,z),error("not on quartic"));
 xx=(2*q*(w+q)+dd*z)/z^2; yy=((xx^2-4*q^2*aa)*z-dd*xx-2*q^2*bb)/(2*q);
 if(!ellisoncurve(dat[5],[xx,yy]),error("incorrect mapping"));return([xx,yy])
}
offNext(dat,pt) = {
 my(g=dat[3],q=dat[4],aa=polcoef(g,4),bb=polcoef(g,3),dd=polcoef(g,1),xx=pt[1],yy=pt[2]);
 if(xx^2==4*q^2*aa,error("exceptional map fiber"));return(dat[1]+(2*q*yy+dd*xx+2*q^2*bb)/(xx^2-4*q^2*aa))
}

assertNext(c,s)=if(!c,error(s));
torNext(dat)={my(g=dat[3],q=dat[4],b=polcoef(g,3),c=polcoef(g,2),d=polcoef(g,1),xx=d^2/(4*q^2)-c);return([xx,(-d*xx-2*q^2*b)/(2*q)]);}
genNext=vector(3);genNext[1]=torNext(datNext);ecNext=datNext[5];
assertNext(ellisoncurve(ecNext,genNext[1])&&offNext(datNext,genNext[1])==datNext[1],"point at second base fiber");
{
for(i=1,2,my(t=[-7/3,11/9][i],T=clead*t,w=nfroots(pairnf,x^2-subst(Vpair,x,T)/datNext[2]));
 assertNext(#w==2,"known quartic point missing");my(P=onNext(datNext,T,w[1]),M=onNext(datNext,T,w[2]));
 assertNext(offNext(datNext,P)==T&&offNext(datNext,M)==T&&elladd(ecNext,P,M)==genNext[1],"incorrect inverse or involution");
 genNext[i+1]=P);
}
print("ELLIPTIC degree-j ",poldegree(minpoly(ecNext.j))," known generators ",#genNext);
