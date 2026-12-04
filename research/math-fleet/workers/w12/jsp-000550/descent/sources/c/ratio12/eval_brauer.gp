ctInputs=concat(vector(103,i,i-52),concat(vector(16,i,(2*i-17)/2),vector(21,i,(i-11)/3)));
ctSqBM(z,pr,u,units,red)={if(!z,return(1));my(v=idealval(pairnf,z,pr));if(v%2,return(0));z=z/u^v;if(pr[1]==2,return(Vec(ideallog(pairnf,z,units))%2==vector(#units.cyc)),return(issquare(nfmodpr(pairnf,z,red))));}
ctEvalBM(t,pr)={my(ds=vector(#ctAb,i,t-ctAb[i]));if(setsearch(Set(ds),0),error("at divisor"));return(sum(i=1,#ds,if(nfhilbert(pairnf,de117,ds[i],pr)<0,2^(i-1),0)));}
ctOutside=0;
{for(i=1,#ctAb,my(fac=idealfactor(pairnf,ctAb[i]),z=0);for(j=1,matsize(fac)[1],my(pr=fac[j,1],v=fac[j,2]);if(v<0&&!setsearch(sNext,pr[1]),my(s=nfhilbert(pairnf,de117,ctAb[i],pr));print("OUTSIDE ",[i,pr[1],pr[3],pr[4],v,s]);if(s<0,z++)));if(z%2,ctOutside+=2^(i-1)));}
print("OUTSIDE OFFSET ",ctOutside);
ctWitnessBM(p)={my(P=idealprimedec(pairnf,p));for(j=1,#P,my(pr=P[j],u=nfbasistoalg(pairnf,pr[2]),r=nfmodprinit(pairnf,pr),units,ok=0,out,t);if(p==2,units=idealstar(pairnf,idealpow(pairnf,pr,2*pr[3]+1),1,2));
 if(ctSqBM(de117,pr,u,units,r),out=0;t="split";ok=1,for(i=1,#ctInputs,t=ctInputs[i];if(ctSqBM(subst(Vpair,x,t)/de117,pr,u,units,r),out=ctEvalBM(t,pr);ok=1;break)));
 if(!ok,error("no local point"));print("BRAUER BASE ",[p,j,t,out]);ctBase=bitxor(ctBase,out));}
ctBase=ctOutside;
for(i=1,#sNext,ctWitnessBM(sNext[i]));
if(nfeltsign(pairnf,de117)!=vector(pairnf.sign[1],i,1),error("real sign"));print("BASE TOTAL ",ctBase);
