fieldNext(1,12);
wpRat=varhigher("sqroot",x);
rtRat=vector(2^#ratNext,j,prod(i=1,#ratNext,if(bittest(j-1,i-1),ratNext[i],1)));
idRat(t)={my(v=numerator(clead*t),w=denominator(clead*t),al=v-w*thetaNext);for(k=1,#repsNext,for(j=1,#rtRat,if(#nfroots(bnNext,wpRat^2-al/(rtRat[j]*repsNext[k])),return(k-1))));error("unknown class");}
for(i=1,6,my(t=[-1,1,-2,2,-1/2,0][i]);print("GLOBAL ",[t,idRat(t)]));
qSqRat(v,p)={if(!v,return(1));my(d=valuation(v,p));if(d%2,return(0));my(u=v/p^d);return(if(p==2,lift(Mod(u,8))==1,kronecker(lift(Mod(u,p)),p)==1));}
spanRat(A,z)={if(setsearch(A,z),return(A));return(setunion(A,Set(vector(#A,i,bitxor(A[i],z)))));}
localRankRat(p)={my(ps=idealprimedec(bnNext,p),cts=vector(#ps,i,ctxNext(ps[i])),sh=vector(#ps,i,sum(j=1,i-1,cts[j][4])),rg=if(p==2,[-1,2,5],[p,lift(znprimroot(p))]),R=[0]);
 for(i=1,#rg,R=spanRat(R,sum(j=1,#ps,2^sh[j]*signNext(rg[i],cts[j]))));
 my(mask=vector(#repsNext,i,sum(j=1,#ps,2^sh[j]*signNext(repsNext[i],cts[j]))),deg=vector(#ps,i,ps[i].e*ps[i].f),n1=sum(i=1,#deg,deg[i]==1),n2=sum(i=1,#deg,deg[i]==2),ub=logint(1+n2+n1*(n1-1)/2,2)+2*(p==2),A=R,basis=List(),ts=concat([0],concat(vector(61,i,(i-31)),vector(61,i,(i-31)/p))));
 for(k=1,#ts,my(t=ts[k],v=numerator(t),w=denominator(t),dd=subst(polyNext,x,t));if(!qSqRat(dd,p),next);my(al=v-w*thetaNext,z=sum(j=1,#ps,2^sh[j]*signNext(al,cts[j])));
 if(!setsearch(A,z),listput(basis,[t,z]);A=spanRat(A,z)));
 my(rank=logint(#A/#R,2),list=select(i->setsearch(A,mask[i+1]),vector(#mask,i,i-1)));
 print("LOCALJ ",[p,deg,ub,rank,Vec(basis),list]);if(rank==ub,return(list),return(vector(#mask,i,i-1)));
}
kkRat=vector(#repsNext,i,i-1);for(i=1,#sNext,my(ss=localRankRat(sNext[i]));kkRat=setintersect(kkRat,ss));print("JOINTJ ",kkRat);
