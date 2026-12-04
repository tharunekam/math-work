\\ Build the unordered-pair field from a reduced root polynomial, then factor the original monic sextic over it.
fieldNext(1,6);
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
\\ Every listed control, including old infinity, has an integral abscissa in s=969/(3t-1).
rev6(G,xdegree)=sum(j=0,xdegree,polcoef(G,j)*(x+969)^j*x^(xdegree-j));
Qpair=rev6(Qpair,2);Vpair=rev6(Vpair,4);polyNext=rev6(polyNext,6);
if(Qpair*Vpair!=polyNext,error("projective transformation"));
quartNext(T0) = {
 my(de=subst(Qpair,x,T0),g=subst(Vpair,x,x+T0)/de,rt,sq=polcoef(g,0),aa=polcoef(g,4),bb=polcoef(g,3),cc=polcoef(g,2),dd=polcoef(g,1),ctrl,sr);
 if(!issquare(subst(polyNext,x,T0),&sr),error("control not on discriminant curve"));rt=sr/de;if(rt^2!=sq,error("wrong base ordinate"));
 my(ec=ellinit([0,cc,0,bb*dd-4*sq*aa,sq*bb^2+aa*dd^2-4*sq*aa*cc],pairnf));
 return([T0,de,g,rt,ec]);
}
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


mask6=[0,40,43];s0List=[-969,-510,-153];s1List=[0,57,323];
dat6=vector(3,i,quartNext(s0List[i]));
seeds6=vector(3,i,my(dat=dat6[i],w=nfroots(pairnf,x^2-subst(Vpair,x,s1List[i])/dat[2]));if(#w!=2,error("second control"));[torNext(dat),onNext(dat,s1List[i],w[1])]);
for(i=1,3,my(dat=dat6[i],P=seeds6[i]);for(j=1,2,if(!ellisoncurve(dat[5],P[j])||offNext(dat,P[j])!=[s0List[i],s1List[i]][j],error("control map/inversion")));print("POINTED ",[mask6[i],dat[1],s1List[i],poldegree(minpoly(dat[5].j))]));
smFac=nffactor(pairnf,rsix);qrSmall=smFac[1,1];if(poldegree(qrSmall)!=2,error("small pair missing"));
pushRoot(mask)=polresultant(qrSmall,lift(repsNext[1+mask]),x);
for(i=1,3,if(#nfroots(pairnf,x^2-pushRoot(mask6[i])/dat6[i][2])!=2,error("pair norm base")));
if(#nfroots(pairnf,x^2-pushRoot(3)),error("unexpected trivial class3"));
