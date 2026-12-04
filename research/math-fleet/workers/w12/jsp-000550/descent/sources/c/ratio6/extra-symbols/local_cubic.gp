qres6(q)={my(a=polcoef(q,3),b=polcoef(q,2),c=polcoef(q,1),d=polcoef(q,0));return(x^3-b*x^2+(a*c-4*d)*x-(a^2*d+c^2-4*b*d));}
Rs=qres6(smFac[2,1]);rel6=rnfinit(pairnf,Rs);absNF=nfinit(rel6);
up6(z)=rnfeltup(rel6,z);
root6=rnfeltreltoabs(rel6,Mod(x,Rs));
ss6=-up6(polcoef(smFac[2,1],3));pp6=up6(polcoef(smFac[2,1],2))-root6;
dl6=(-2*up6(polcoef(smFac[2,1],1))-ss6*root6)/(4*pp6-ss6^2);cl6=(root6-dl6*ss6)/2;
vnew6=varhigher("sum6",x);summ6=Mod(vnew6,vnew6^2-ss6*vnew6+pp6);
wnew6=varhigher("rr6",vnew6);fre6=Mod(wnew6,wnew6^2-summ6*wnew6+cl6+dl6*summ6);
original6=subst(lift(thetaNext),x,fre6);shifted6=969/(original6-1)-s0List[1];
shortRoot=-up6(polcoef(dat6[1][3],4))*trace(norm(shifted6))+up6(Ebas.a2/3);
if(shortRoot^3-up6(Ebas.c4)*shortRoot/48-up6(Ebas.c6)/864,error("wrong common torsion root"));
absTags=vector(#tagAll,i,up6(polcoef(tagAll[i],0))+shortRoot*up6(polcoef(tagAll[i],1)));
print("ABSOLUTE CUBIC ",[poldegree(absNF.pol),absNF.sign,absNF.disc]);
localBits(z,ps,reds)={my(t=0);for(k=1,#ps,my(unit,v=nfeltval(absNF,z,ps[k],&unit));if(v==+oo,error("zero Kummer component"));t+=(v%2+2*!issquare(nfmodpr(absNF,unit,reds[k])))*4^(k-1));return(t);}
addSpan6(S,z)=if(setsearch(S,z),S,Set(concat(S,vector(#S,j,bitxor(S[j],z)))));
images6(p,i,target,P,qs,reds,cols)={
 my(S=[0],E=dat6[target][5],s=if(target==1,[1,2],[1,3,4]),needed=2^(#qs-1),spec=List());
 for(j=1,#s,S=addSpan6(S,cols[s[j]]));if(#S>needed,error("dimension discrepancy"));if(#S==needed,return([S,[]]));
 my(M=ellchangecurve(E,elllocalred(E,P)[3]),sc=M.c6*Ebas.c4/(M.c4*Ebas.c6),rb=up6(sc)*shortRoot,sh=M.b2/12);
 my(ctx=ctxB(P),pi=ctx[2],nn=min(80,p^P[4]),rr=vector(15,j,pairnf.zk[j]));
 for(i0=1,900,my(c=if(i0<=90,(i0-1)%nn+floor((i0-1)/nn)*pi,rr[1+(i0%15)]+floor(i0/15)*pi),d=(M.a1*c+M.a3)^2+4*(c^3+M.a2*c^2+M.a4*c+M.a6));
 if(sqB(d,ctx),my(bit=localBits(up6(c+sh)-rb,qs,reds),T=addSpan6(S,bit));if(#T>#S,listput(spec,[i0,bit]);S=T));if(#S==needed,break));
 return([S,Vec(spec)]);
}
{for(pn=1,3,my(p=[3,7,71][pn],ps=idealprimedec(pairnf,p));for(i=1,#ps,my(P=ps[i],qs=rnfidealprimedec(rel6,P),reds=vector(#qs,j,nfmodprinit(absNF,qs[j])),cols=vector(#absTags,j,localBits(absTags[j],qs,reds)),s0=images6(p,i,1,P,qs,reds,cols),s43=images6(p,i,3,P,qs,reds,cols));print("CUBIC LOCAL ",[p,i,#qs,cols,s0,s43])));}

z45=varhigher("z45",wnew6);testSq=prod(i=5,8,absTags[i]);
rrCheck=nfroots(absNF,z45^2-testSq);if(#rrCheck!=2||rrCheck[1]^2!=testSq,error("global relation failed"));print("EXACT TAG RELATION ",[240,#rrCheck]);
