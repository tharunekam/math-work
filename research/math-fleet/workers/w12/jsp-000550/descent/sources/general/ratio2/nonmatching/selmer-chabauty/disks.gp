ec=qtwo[2][5];kp=idealprimedec(pairnf,2);if(vector(2,k,kp[k][3]*kp[k][4])!=[12,3],error("wrong local degrees"));
ptglob=vector(5,i,vector(2,j,Mod(Polrev(rawPts[i][j][2],y),pairpoly)/rawPts[i][j][1]));if(#select(pt->!ellisoncurve(ec,pt),ptglob),error("invalid global controls"));
getLocal(ki)={
 crtStart(ki,115);actStar=idealstar(pairnf,idealpow(pairnf,actP,2*actP[3]+1),2);my(ch=elllocalred(ec,actP)[3],E=ellchangecurve(ec,ch),u=nfbasistoalg(pairnf,actP[2]),w=select(v->v[1]==2&&v[2]==2&&v[3]==ki,smallwits)[1][4]);
 actLog=ellformallog(E,20,varhigher("llh",x));if(vecmin(vector(5,j,idealval(pairnf,E[j],actP)))<0,error("nonintegral local model"));
 my(lw=vector(#w,j,my(n=w[j][1],z=w[j][2],a=if(z,sum(k=0,logint(z,2),bittest(z,k)*u^k)*u^n,0),rhs=4*a^3+E.b2*a^2+2*E.b4*a+E.b6,b=bd(bs(bfind(rhs),be(E.a1*a+E.a3)),be(2)));logB(E,[be(a),b])),
 lc=vector(5,j,my(pt=ellchangepoint(ptglob[j],ch));logB(E,[be(pt[1]),be(pt[2])])),mn=vecmin(apply(v->v[2],concat(lw,lc)))/actP.e);
 if(mn<16,error("precision under sixteen"));print("SC CERTIFIED LOGS ",[ki,#lw,#lc,floor(mn)]);
 return([ch,apply(v->v[1],lw),apply(v->v[1],lc)]);
}
ld=vector(2,k,getLocal(k));rr=512;ML=2^20;
intcol(v)=lift(Mod(nfalgtobasis(pairnf,v)*rr,ML));
localCols=concat(vector(2,i,apply(z->intcol(z),ld[i][2])));HH=mathnf(matconcat([Mat(localCols),ML*matid(15)]));
if(matsnf(HH)!=[2048,1024,1024,1024,1024,512,512,512,512,512,512,512,256,256,128],error("local lattice mismatch"));
ccol(v)=HH^(-1)*intcol(v);
cols=Mat(vector(5,j,ccol(ld[1][3][j]+ld[2][3][j])));cb=ccol(sum(i=1,2,sum(j=1,#ld[i][2],bittest(bCoords[i],j-1)*ld[i][2][j])));
if(denominator(cols)!=1||denominator(cb)!=1||lift(matker(Mod(cols,2)))!=Mat([0,0,1,1,1]~),error("unexpected unsaturated lattice"));
satCols=cols;satCols[,3]=(cols[,3]+cols[,4]+cols[,5])/2;if(matrank(Mod(satCols,2))!=5,error("saturation failed"));
piv=matindexrank(Mod(satCols,2))[1];other=select(k->!setsearch(Set(piv),k),[1..15]);
proj(U)=vecextract(U,other,"..")-vecextract(satCols,other,"..")*vecextract(satCols,piv,"..")^(-1)*vecextract(U,piv,"..");
prloc(v)=proj(Mat(ccol(v)))[,1];
bits(q)={my(v=valuation(q,2));if(denominator(q)%2==0||v>100,error("nonprimitive normalization"));return([v,sum(j=1,#q,2^(j-1)*lift(Mod(q[j]/2^v,2)))]);}
if(proj(cols)!=0,error("pivot projection"));bline=bits(proj(Mat(cb))[,1]);if(bline!=[0,46],error("wrong residual B line"));print("SC SATURATED QUOTIENT ",[Vec(piv),bline]);
dat=qtwo[2];T0=72/7;ws=nfroots(pairnf,x^2-subst(Vpair,x,T0)/dat[2]);P0=tocurve2(dat,T0,ws[1]);C4=ellsub(ec,ellmul(ec,ptglob[4],2),ptglob[1]);D4=ellsub(ec,ptglob[1],C4);
if(P0!=C4||tocurve2(dat,T0,ws[2])!=D4,error("signed overlap control"));w0=ws[1];zu=T0-18;xp=(dat[4]*subst(deriv(dat[3]),x,zu)/w0+polcoef(dat[3],1))/zu^2-2*P0[1]/zu;derw=9*xp/(2*P0[2]);if(derw*w0!=-9/2,error("invariant differential pullback"));
hh=subst(Vpair,x,T0+72*x)/subst(Vpair,x,T0)-1;
for(i=1,2,for(j=1,4,if(idealval(pairnf,polcoef(hh,j),kp[i])/kp[i].e<2+2*j/3,error("analytic binomial bound"))));
powN=32;fq=vector(powN,n,0);fq[1]=1;
for(n=1,powN-1,fq[n+1]=-sum(k=1,min(4,n),(n-k/2)*polcoef(hh,k)*fq[n-k+1])/n);
qcoef=vector(2,i,crtStart(i,115);my(omega=derw*ld[i][1][1]);if(idealval(pairnf,omega,kp[i])/kp[i].e< -7/12,error("derivative bound"));vector(powN,n,bc(8*omega*fq[n]/n,1000000)[1]));
mixed0=prloc((2*ld[1][3][4]-ld[1][3][1])+(2*ld[2][3][1]-2*ld[2][3][4]));
doSector(s)={
 my(mixed=(s==-1),cs=vector(powN,j,prloc(qcoef[1][j]+s*qcoef[2][j])),co=if(mixed,mixed0,Col(vector(10))),seen=List());
 if(vecmin(vector(powN,j,valuation(cs[j],2)))<3,error("nonintegral disk logarithm"));
 for(u=0,15,my(Z=Col(vector(10)));forstep(j=powN,1,-1,Z=u*Z+cs[j]);if(mixed,Z=u*Z+co);my(b=bits(Z));if(b[1]>=4||b[2]==bline[2],error("disk not excluded"));listput(seen,b));
 my(r=Set(Vec(seen)));print("SC SECTOR ",[s,r]);if(r!=if(mixed,[[1,745]],[[3,220],[3,635]]),error("unexpected disk classes"));
}
doSector(1);doSector(-1);print("SC CONDITIONAL EXCLUSION VERIFIED");
