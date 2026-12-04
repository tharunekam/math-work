if(outer6!=Polrev(raw[2][1]) || m15!=Polrev(raw[5][1]),error("wrong outer or matching field"));
if(vecmax(abs(Vec(matchraw)))>(1+boundm)^15 || vecmax(abs(Vec(outerraw)))>(1+boundo)^6,error("CRT representative outside proven box"));
sumpair=polresultant(subst(rsix,x,y),subst(rsix,x,x-y),y)/(64*subst(rsix,x,x/2));
if(!issquare(sumpair,&pairR) || polredbest(pairR)!=Polrev(raw[4][1]),error("wrong inner pair field"));
{
for(k=1,#raw,my(pol=Polrev(raw[k][1]),n=nfinit(pol),u=apply(v->Mod(Polrev(v[2])/v[1],pol),raw[k][2]));
 if(n.disc!=raw[k][3] || n.sign!=raw[k][4],error("field invariant mismatch"));
 for(i=1,#u,if(idealhnf(n,u[i])!=matid(poldegree(pol)),error("supplied element not a unit")));
 if(k==1,my(b=bnfinit(n,1));if(bnfcertify(b)!=1||b.no!=1||b.tu[1]!=2,error("natural degree-six BNF"));
   my(v=vector(#u,i,bnfisunit(b,u[i])),mm=matrix(#u,#u,i,j,v[j][i]));
   if(abs(matdet(mm))!=1,error("small regulator index"));
   for(i=1,#u,if(prod(j=1,#u,b.fu[j]^v[i][j])*b.tu[2]^v[i][#u+1]!=u[i],error("inexact unit identity")));
   print("NATURAL CERTIFIED UNIT INDEX ",abs(matdet(mm))));
 if(k==2,my(b=bnfinit(n,1));if(bnfcertify(b,1)!=1||b.no!=2,error("outer class quotient"));
   print("OUTER CERTIFIED CLASS DIVISOR ",b.no));
 print("FIELD CHECK ",[k,n.disc,n.sign,#u]));
}
