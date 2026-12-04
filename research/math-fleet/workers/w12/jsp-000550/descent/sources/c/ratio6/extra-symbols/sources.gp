moreMasks=[5,6,57,58];
moreSlopes=[[2,-56/5],[1/2,-10/7],[-1/2,10],[-2,-52/5,19/4]];
oldToS(t)=969/(3*t-1);
pointsFor6(dat,ts)={
 my(E=dat[5],pts=[torNext(dat)]);
 for(j=2,#ts,my(s=oldToS(ts[j]),w=nfroots(pairnf,x^2-subst(Vpair,x,s)/dat[2]));if(#w!=2,error("quartic root"));pts=concat(pts,[onNext(dat,s,w[1])]));return(pts);
}
moreHalf(E,pp)={
 my(sweep=List());for(i=1,12,my(change=0);
 for(m=1,2^#pp-1,my(P=[0],last=0);for(k=1,#pp,if(bittest(m,k-1),P=elladd(E,P,pp[k]);last=k));
 if(#P==1,pp=vecextract(pp,2^#pp-1-2^(last-1));listput(sweep,[m,0]);change=1;break);
 my(h=halfC(E,P));if(#h,pp[last]=h;listput(sweep,[m,1]);change=1;break));
 if(!change,print("HALF BASIS ",[Vec(sweep),#pp]);return(pp)));error("saturation not terminated");
}
extraDat=vector(4,i,quartNext(oldToS(moreSlopes[i][1])));
extraPts=vector(4,i,moreHalf(extraDat[i][5],pointsFor6(extraDat[i],moreSlopes[i])));
{for(i=1,4,if(#nfroots(pairnf,x^2-pushRoot(moreMasks[i])/extraDat[i][2])!=2,error("mask mismatch"));print("ANCHOR ",[moreMasks[i],moreSlopes[i],#extraPts[i]]));}
symDat=List();symPts=List();symNames=List();symA=List();symB=List();symChi=List();symTag=List();
{for(i=1,4,my(dat=extraDat[i],E=dat[5],s=E.c6*Ebas.c4/(E.c4*Ebas.c6));for(j=2,#extraPts[i],my(P=extraPts[i][j],a=toOld(offNext(dat,P)),b=toOld(dat[1]),chi=dgoal/dat[2]);listput(symDat,dat);listput(symPts,P);listput(symNames,[moreMasks[i],j]);listput(symA,a);listput(symB,b);listput(symChi,chi);listput(symTag,P[1]+E.a2/3-s*x);print("DIVISOR ",[moreMasks[i],j,poldegree(minpoly(a)),b,nfeltsign(pairnf,chi)])));}
tagAll=concat(tags6,Vec(symTag));{my(A=matrix(0,#tagAll),rows=List());forprime(p=11,1300,if(setsearch(sNext,p)||969%p==0||poldisc(pairpoly)%p==0,next);my(rs=polrootsmod(pairpoly,p));for(i=1,#rs,my(v=rs[i],rt=polrootsmod(x^3-red6(Ebas.c4,v)*x/48-red6(Ebas.c6,v)/864,p));for(j=1,#rt,my(vals);iferr(vals=vector(#tagAll,k,red6(subst(tagAll[k],x,rt[j]),v)),problem,next);if(!vecprod(vals),next);my(bits=vector(#tagAll,k,!issquare(vals[k])),N=matconcat([A;Mat(bits)]));if(matrank(Mod(N,2))>matsize(A)[1],A=N;listput(rows,[p,lift(v),lift(rt[j]),bits]))));if(#rows==#tagAll,break));print("COHOMOLOGY ",[matsize(A)[1],#tagAll,Vec(rows)]);}
{for(i=1,#sNext,my(p=sNext[i],ps=idealprimedec(pairnf,p),ctx=vector(#ps,k,ctxB(ps[k])),bad=vector(#symChi,j,select(k->!sqB(symChi[j],ctx[k]),[1..#ps])));print("NEW CHARACTER ",[p,bad]));}
