\\ Local solubility of the seven induced norm quartics (addition of B does not change solubility).
ctResidues(pr,r) = {
 my(reps=[0],keys=List([nfmodpr(pairnf,0,r)]),p=pr[1]);
 for(j=1,poldegree(pairpoly),my(a=pairnf.zk[j],ar=nfmodpr(pairnf,a,r));if(setsearch(Set(Vec(keys)),ar),next);
 my(old=reps);reps=concat(vector(p,i,vector(#old,k,old[k]+(i-1)*a)));keys=List(vector(#reps,i,nfmodpr(pairnf,reps[i],r)));
 if(#reps==p^pr[4],break));
 if(#Set(Vec(keys))!=pr[1]^pr[4],error("residue representatives"));return(reps);
}
ctSq(z,pr,u,units,red) = {
 if(!z,return(1));
 my(v=idealval(pairnf,z,pr));if(v%2,return(0));z=z/u^v;
 if(pr[1]==2,return(Vec(ideallog(pairnf,z,units))%2==vector(#units.cyc)),return(issquare(nfmodpr(pairnf,z,red))));
}
ctBall(f,pr,u,units,red,reps,h) = {
 ctCalls++;my(z=polcoef(f,0),cut,low,maybe=0);
 if(ctSq(z,pr,u,units,red),return(1));
 cut=idealval(pairnf,z,pr)+if(pr[1]==2,2*pr[3],0);
 low=vecmin(vector(4,j,idealval(pairnf,polcoef(f,j),pr)));
 if(low>cut,return(-1));if(h>=24,return(0));
 for(i=1,#reps,my(r=ctBall(subst(f,x,u*x+reps[i]),pr,u,units,red,reps,h+1));if(r==1,return(1));if(r==0,maybe=1));
 return(if(maybe,0,-1));
}
ctAt(k,pr) = {
 my(u=nfbasistoalg(pairnf,pr[2]),r=nfmodprinit(pairnf,pr),units,reps,f=normFour(k),scale,res,other);
 if(idealval(pairnf,u,pr)!=1,error("bad uniformizer"));
 if(pr[1]==2,units=idealstar(pairnf,idealpow(pairnf,pr,2*pr[3]+1),1,2));
 if(ctSq(ch6[3],pr,u,units,r),return([1,0]));
 reps=ctResidues(pr,r);
 scale=vecmin(vector(4,j,if(polcoef(f,4-j),floor(idealval(pairnf,polcoef(f,4-j),pr)/j),+oo)));
 f=subst(f,x,u^scale*x)/(u^(4*scale)*ch6[3]);
 ctCalls=0;res=ctBall(f,pr,u,units,r,reps,0);
 if(res!=1,other=ctBall(simplify(x^4*subst(f,x,1/x)),pr,u,units,r,reps,0);res=max(res,other));
 return([res,ctCalls]);
}


normFour(k)={my(P=Hpts6[k],A=ec6[k].a2,D=ec6[k].a4,u=P[1],v=P[2]);return(x^4-2*(A+3*u)*x^2-8*v*x+(A+u)^2-4*(D+A*u+u^2));}
{my(ps=idealprimedec(pairnf,7),cases=[[1,2,-1],[2,2,-1],[3,2,1],[3,4,-1]]);for(i=1,#cases,my(z=cases[i],res=ctAt(z[1],ps[z[2]]));if(res[1]!=z[3],error("transfer discrepancy"));print("TRANSFER ",[z[1],z[2],res]));}
