\\ The explicit nonzero Kummer target and independent local solubility of its quartic.
cub0=x^3+eNorm.a2*x^2+eNorm.a4*x+eNorm.a6;
if(#nfroots(pairnf,cub0)||matsize(nffactor(pairnf,Vpair))[1]!=1,error("incorrect S4 action"));
kap117=Bnorm[1]-Mod(x,cub0);if(norm(kap117)!=Bnorm[2]^2,error("Kummer norm"));
print("KUMMER ",[poldegree(cub0),#nfroots(pairnf,cub0),#nfroots(pairnf,Vpair),norm(kap117)==Bnorm[2]^2]);
rNorm1=subst(Vpair,x,-3);rNorm2=subst(Vpair,x,6);
for(i=1,4,my(z=[rNorm1,rNorm2,rNorm1*rNorm2/de117,de117][i],n=#nfroots(pairnf,x^2-z));if(n!=[0,0,2,0][i],error("wrong divisor product"));print("DIVISOR PRODUCT ",[i,n]));
tsLocal=concat(vector(2*51+1,i,i-52),concat(vector(16,i,(2*i-17)/2),vector(21,i,(i-11)/3)));
local117(p)={my(P=idealprimedec(pairnf,p),out=List());
 for(j=1,#P,my(pr=P[j],u=nfbasistoalg(pairnf,pr[2]),ctx,found=0);if(idealval(pairnf,u,pr)!=1,error("bad uniformizer"));
 if(p==2,ctx=idealstar(pairnf,idealpow(pairnf,pr,2*pr[3]+1),1,2),ctx=nfmodprinit(pairnf,pr));
 for(k=1,#tsLocal,my(t=tsLocal[k],z=subst(Vpair,x,t)/de117,v=idealval(pairnf,z,pr),un);if(v%2,next);un=z/u^v;
 if(if(p==2,Vec(ideallog(pairnf,un,ctx))%2==vector(#ctx.cyc),issquare(nfmodpr(pairnf,un,ctx))),listput(out,[j,pr.e,pr.f,t,v]);found=1;break));
 if(!found,error("missing local quartic point",[p,j])));
 print("LOCAL QUARTIC ",[p,Vec(out)]);return(out);
}
for(i=1,#sNext,local117(sNext[i]));
{my(R=vector(pairnf.sign[1],i,List()));for(i=1,#tsLocal,my(t=tsLocal[i],sz=nfeltsign(pairnf,subst(Vpair,x,t)/de117));for(j=1,#R,if(!#R[j]&&sz[j]>0,listput(R[j],t))));if(vecmin(vector(#R,j,#R[j]))!=1,error("missing real quartic point"));print("REAL QUARTIC ",R);}
