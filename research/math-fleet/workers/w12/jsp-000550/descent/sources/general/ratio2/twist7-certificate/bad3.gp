read("even.gp");read("bad3_cells.gp");initEven(1);pr=3;
padJ=350; precJ=O(3^padJ);
sqrtnear(v,z,h)={my(w);if(!issquare(v,&w),return([]));if(valuation(w-z,3)<h,w=-w);if(valuation(w-z,3)<h,return([]));return([w])}
fromJ(t,z)={my(s=1/(t-cEven));return([s,z*s^3]);}
{
my(t=3^9+precJ,v=3^10+precJ,Z=sqrtnear(subst(dOrig,x,t),6,3)[1],W=sqrtnear(subst(Polrev(Vec(dOrig)),x,v),3,3)[1]);
my(A=fromJ(t,Z),B=fromJ(1/v,W/v^3));ref=pairEven(A[1],A[2],B[1],B[2],0);
}
refkey=pedEven(ref);
zeroJ(A)={my(V=pedEven(A)-refkey);if(vecmin(apply(v->padicprec(v,3),V))<1,error("insufficient compare"));return(vecmin(apply(v->valuation(v,3),V))>=1);}
locJ(A)={if(#A==0,return(0));for(k=1,#lk,if(zeroJ(sumEven(A,lk[k])),return(k-1)));return(-1);}
plusJ(A,B)={if(#A==0,return(B));if(#B==0,return(A));if(A==B,return(dblEven(A)));return(sumEven(A,B));}
appendJ(A)={my(pos=locJ(A));if(pos>=0,return(pos));my(B=A,k=1,old=#blocks,rel);while((rel=locJ(B))<0,B=plusJ(B,A);k++;if(k>64,error("no period")));listput(orders,k);listput(rels,rel);B=[];for(i=1,k-1,B=plusJ(A,B);for(j=1,old,my(C=plusJ(B,blocks[j]));listput(blocks,C);listput(lk,sumEven(ref,negEven(C)))));if(#blocks>64,error("group overflow"));return(old)}
blocks=List([[]]);lk=List([ref]);orders=List();rels=List();gs=List();cs=List();gsrc=[[-1,9],[1,3],[2,30]];
{
for(i=1,4,
 my(P);
 if(i<=3,my(t=gsrc[i][1]+3^(11+i)+precJ,w=sqrtnear(subst(dOrig,x,t),gsrc[i][2],5)[1]);P=knownEven(t,w),
 my(v=3^14+precJ,w=sqrtnear(subst(Polrev(Vec(dOrig)),x,v),-3,5)[1]);P=knownEven(1/v,w/v^3));
 listput(gs,appendJ(multEven(P,5))));
print("GLOBAL ",[Vec(orders),Vec(rels),Vec(gs)]);
for(i=1,#disksJ,my(r=disksJ[i],got=0);for(j=0,3^4,my(t=r[1]+27*(j+3^7)+precJ,w=sqrtnear(subst(dOrig,x,t),r[2],3));if(#w,my(P=multEven(knownEven(t,w[1]),5));listput(cs,[r,appendJ(P)]);got=1;break));if(!got,error("no lift ",r)));
print("BAD3 ",[64,Vec(orders),Vec(rels),Vec(gs),Vec(cs)]);
}
