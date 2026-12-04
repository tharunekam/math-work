{for(i=1,#symPts,my(a=symA[i],b=symB[i],da=denominator(nfalgtobasis(pairnf,a)),db=denominator(b),pp=Vec(factor(lcm(da,db))[,1]),bit=0);for(j=1,#pp,if(setsearch(sNext,pp[j]),next);my(P=idealprimedec(pairnf,pp[j]));for(k=1,#P,if(nfhilbert(pairnf,symChi[i],if(idealval(pairnf,a,P[k])<0,a,1)/if(b&&idealval(pairnf,b,P[k])<0,b,1),P[k])<0,bit=1-bit;print("NONZERO OUTSIDE ",[i,pp[j],k]))));print("FIXED GOOD ",[i,bit,pp]));}

stableSym(f,P,h)={
 my(v=idealval(pairnf,polcoef(f,0),P));
 if(v==+oo,return(0));for(j=1,poldegree(f),if(idealval(pairnf,polcoef(f,j),P)+j*h*P[3]<=v,return(0)));
 return(1);
}
symDisk(p,rv,t,h) = {
 my(val=0,stable=1,qF=subst(if(rv,x^4*subst(Vmon,x,3/x),subst(Vmon,x,3*x))/dgoal,x,x+t));
 for(j=1,#ctD,my(P=ctD[j][1]);if(stableSym(qF,P,h)&&!sqB(polcoef(qF,0),ctD[j]),return());
 for(k=1,#symPts,if(!charD[k][j],next);
 my(fn=subst(if(rv,3-symA[k]*x,3*x-symA[k]),x,x+t),fd=subst(if(rv,3-symB[k]*x,3*x-symB[k]),x,x+t));
 if(stableSym(fn,P,h)&&stableSym(fd,P,h),if(nfhilbert(pairnf,symChi[k],polcoef(fn,0)/polcoef(fd,0),P)<0,val=bitxor(val,2^(k-1))),stable=0)));
 if(stable,listput(symRows,[rv,t,h,val]);return());if(h>=12,error("unresolved local disk"));for(k=0,p-1,symDisk(p,rv,t+k*p^h,h+1));
}
doSym(p)={
 my(ps=idealprimedec(pairnf,p));ctD=vector(#ps,j,ctxB(ps[j]));charD=vector(#symPts,k,vector(#ps,j,!sqB(symChi[k],ctD[j])));symRows=List();
 if(p==3,symDisk(p,1,0,1),if(p==7,for(i=1,3,symDisk(p,0,[0,2,4][i],1));symDisk(p,1,0,1),for(j=0,p-1,symDisk(p,0,j,1));symDisk(p,1,0,1)));
 print("LOCAL SYMBOLS ",[p,#symRows,Set(vector(#symRows,j,symRows[j][4]))]);print("ALL DISKS ",[p,Vec(symRows)]);
}
doSym(3);doSym(7);doSym(71);
