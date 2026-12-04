\\ Build the unordered-pair field from a reduced root polynomial, then factor the original monic sextic over it.
rsix=red2[1];
rsums=polresultant(subst(rsix,x,y),subst(rsix,x,x-y),y)/(64*subst(rsix,x,x/2));
if(!issquare(rsums,&pairpolraw)||poldegree(pairpolraw)!=15,error("incorrect pair resolvent"));
pairpoly=subst(polredbest(pairpolraw),x,y);
pairnf=nfinit(pairpoly);
facpair=nffactor(pairnf,poly2);
if(matsize(facpair)!=[2,2]||poldegree(facpair[1,1])!=2||poldegree(facpair[2,1])!=4,error("wrong pair factorization"));
Qpair=facpair[1,1];Vpair=facpair[2,1];if(Qpair*Vpair!=poly2,error("unverified pair factors"));
print("PAIR FIELD ",pairpoly," disc ",pairnf.disc," signature ",pairnf.sign);
print("PAIR FACTORS degrees ",[poldegree(Qpair),poldegree(Vpair)]);
quart43data(T0) = {
 my(de=subst(Qpair,x,T0),g=subst(Vpair,x,x+T0)/de,rt,sq=polcoef(g,0),aa=polcoef(g,4),bb=polcoef(g,3),cc=polcoef(g,2),dd=polcoef(g,1),ctrl,sr);
 if(!issquare(subst(poly2,x,T0),&sr),error("control not on discriminant curve"));rt=sr/de;if(rt^2!=sq,error("wrong base ordinate"));
 my(ec=ellinit([0,cc,0,bb*dd-4*sq*aa,sq*bb^2+aa*dd^2-4*sq*aa*cc],pairnf));
 return([T0,de,g,rt,ec]);
}
qtwo=vector(2,i,quart43data([-18,18][i]));
tocurve2(dat,T,w) = {
 my(z=T-dat[1],g=dat[3],q=dat[4],aa=polcoef(g,4),bb=polcoef(g,3),dd=polcoef(g,1),xx,yy);
 if(!z,error("base fiber handled separately"));if(w^2!=subst(g,x,z),error("not on quartic"));
 xx=(2*q*(w+q)+dd*z)/z^2; yy=((xx^2-4*q^2*aa)*z-dd*xx-2*q^2*bb)/(2*q);
 if(!ellisoncurve(dat[5],[xx,yy]),error("incorrect mapping"));return([xx,yy])
}
invcurve2(dat,pt) = {
 my(g=dat[3],q=dat[4],aa=polcoef(g,4),bb=polcoef(g,3),dd=polcoef(g,1),xx=pt[1],yy=pt[2]);
 if(xx^2==4*q^2*aa,error("exceptional map fiber"));return(dat[1]+(2*q*yy+dd*xx+2*q^2*bb)/(xx^2-4*q^2*aa))
}
for(i=1,2,my(dat=qtwo[i],ec=dat[5]);print("ELLIPTIC ",[if(i==1,4,7),dat[1],poldegree(minpoly(ec.j)),ec.disc!=0]));
for(i=1,3,my(j=[1,2,2][i],T=[-9/2,9/2,72/7][i],dat=qtwo[j],v=subst(Vpair,x,T)/dat[2],ws=nfroots(pairnf,x^2-v));if(#ws!=2,error("missing control"));for(k=1,2,my(pt=tocurve2(dat,T,ws[k]));if(invcurve2(dat,pt)!=T,error("inverse-map failure")));print("CONTROL INVERSE ",[if(j==1,4,7),T/9]));
