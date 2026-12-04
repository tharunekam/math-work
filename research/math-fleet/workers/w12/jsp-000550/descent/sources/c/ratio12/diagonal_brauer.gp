\\ Rational direction T in every completion is the same rational p-adic coordinate at all primes over p.
bmStable(f,pr,n)={my(v=idealval(pairnf,polcoef(f,0),pr),lim=if(pr[1]==2,2*pr[3],0));if(v==+oo,return(0));for(j=1,poldegree(f),if(idealval(pairnf,polcoef(f,j),pr)+j*n*pr[3]<=v+lim,return(0)));return(1);}
bmDiag(p,rev,a,h) = {
 bmCalls++;my(zbit=0,stable=1,allSq=1,vec, f=subst(if(rev,simplify(x^4*subst(Vpair,x,1/x)),Vpair)/de117,x,x+a),d=vector(#ctAb,i,subst(if(rev,x*(1-ctAb[i]*x),x-ctAb[i]),x,x+a)));
 for(j=1,#bmPlaces,my(line=bmPlaces[j],pr=line[1],u=line[2],unit=line[3],r=line[4],sf=bmStable(f,pr,h));if(sf,if(!ctSqBM(polcoef(f,0),pr,u,unit,r),return()),allSq=0);
 for(i=1,#d,if(bmStable(d[i],pr,h),if(nfhilbert(pairnf,de117,polcoef(d[i],0),pr)<0,zbit=bitxor(zbit,2^(i-1))),stable=0)));
 if(stable&&(allSq||zbit==if(p==2,0,1)),listput(bmDiagOut,[rev,a,h,zbit]);return());
 if(h>=15,error("inconclusive precision"));
 for(b=0,p-1,bmDiag(p,rev,a+b*p^h,h+1));
}
bmDiagPrime(p)={my(P=idealprimedec(pairnf,p));bmPlaces=List();
 for(j=1,#P,my(pr=P[j],u=nfbasistoalg(pairnf,pr[2]),red=nfmodprinit(pairnf,pr),units);if(p==2,units=idealstar(pairnf,idealpow(pairnf,pr,2*pr[3]+1),1,2));if(!ctSqBM(de117,pr,u,units,red),listput(bmPlaces,[pr,u,units,red])));
 bmDiagOut=List();bmCalls=0;
 if(p==2,bmDiag(2,0,2,2),bmDiag(p,0,0,0);bmDiag(p,1,0,1));
 print("COMMON EVALUATIONS ",[p,bmCalls,Set(vector(#bmDiagOut,i,bmDiagOut[i][4])),Vec(bmDiagOut)]);
}
bmDiagPrime(2);
bmDiagPrime(13);

bmFullWitness(p,cands)={
 my(P=idealprimedec(pairnf,p),ctx=vector(#P,j,my(pr=P[j]);[pr,nfbasistoalg(pairnf,pr[2]),if(p==2,idealstar(pairnf,idealpow(pairnf,pr,2*pr[3]+1),1,2),0),nfmodprinit(pairnf,pr)]));
 for(k=1,#cands,my(t=cands[k],v=subst(Vpair,x,t)/de117,ans=0,ok=1);
 for(j=1,#ctx,my(r=ctx[j]);if(!ctSqBM(v,r[1],r[2],r[3],r[4]),ok=0;break);ans=bitxor(ans,ctEvalBM(t,r[1])));
 if(ok,print("SIMULTANEOUS LOCAL POINT ",[p,t,ans]);return(ans)));
 error("missing common local witness",p);
}
if(bitxor(ctOutside,bitxor(bmFullWitness(2,[2,6,10,14]),bmFullWitness(13,vector(13,k,10+13*(k-1)))))!=0,error("wrong Brauer-Manin total"));
