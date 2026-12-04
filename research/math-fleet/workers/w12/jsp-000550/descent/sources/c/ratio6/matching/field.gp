\\ Input is pair.gp. Three complementary pairs give the ordered-flag cubic,
\\ and the sum of the three pair-products is the unmarked matching invariant.
sm6=nffactor(pairnf,rsix);q6=sm6[1,1];v6=sm6[2,1];
res6(q)={my(a=polcoef(q,3),b=polcoef(q,2),c=polcoef(q,1),d=polcoef(q,0));return(x^3-b*x^2+(a*c-4*d)*x-(a^2*d+c^2-4*b*d));}
rr6=res6(v6);rrnf=rnfinit(pairnf,rr6);nr45=nfinit(rrnf);
rho6=Mod(x,rr6)+polcoef(q6,0);
rhoabs=rnfeltreltoabs(rrnf,rho6);
polyM=minpoly(rhoabs);
if(poldegree(polyM)!=15||!polisirreducible(polyM),error("matching invariant"));
redM=polredbest(polyM,1);fnM=redM[1];relM=subst(lift(modreverse(redM[2])),x,rho6);
if(subst(fnM,x,relM),error("embedding of reduced matching field"));
nfM=nfinit(fnM);sP=[2,3,5,7,71,2141];mp=concat(vector(#sP,i,idealprimedec(nfM,sP[i])));
if(matsize(sm6)!=[2,2]||poldegree(q6)!=2||poldegree(v6)!=4,error("sextic factorization"));
print("MATCH FIELD ",[fnM,nfM.disc,nfM.sign,#mp]);
