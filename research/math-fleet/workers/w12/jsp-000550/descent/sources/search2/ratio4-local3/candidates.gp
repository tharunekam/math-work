initEven(5);
ref4=pairEven(-1/5,12*(-1/5)^3,-9/64,(155/81)*(-9/64)^3,0);
gs4=[knownEven(-1,15),knownEven(1,9),knownEven(-2,12),knownEven(2,36),infEven()];
neutral4=[x^0,0];
zero4(A)={my(v=pedEven(rawEven(A,ref4))-pedEven(ref4));return(vecmin(apply(z->valuation(z,3),v))>=1);}
line4(a,b,c)={my(ans=neutral4,z=[a,b,c]);for(i=1,3,if(z[i],ans=rawEven(ans,rawMult(gs4[i],z[i]))));return(ans);}
{
for(i=1,5,for(j=0,5,if(zero4(rawMult(gs4[i],2^j)),print("ORDER ",[i,2^j]);break)));
for(a=0,3,for(b=0,3,for(c=0,7,if(zero4(line4(a,b,c)),print("REL ",[a,b,c])))));
}
refkey4=apply(z->lift(Mod(z,3)),pedEven(ref4));
to3(A)=vector(2,j,A[j]*(1+O(3^400)));
eq4(Q,C)={my(U=sumEven(Q,C),d=pedEven(U));if(vecmin(apply(z->padicprec(z,3),d))<1,error("precision"));return(vecmin(apply(z->valuation(z,3),d-pedEven(ref4)))>=1);}
{
my(cc=List(),cs=List());
for(a=0,3,for(b=0,3,for(c=0,3,my(R=line4(a,b,c));listput(cc,[a,b,c]);listput(cs,to3(rawEven(ref4,negEven(R))));
 for(j=4,5,if(zero4(rawEven(gs4[j],negEven(R))),print("GEN ",[j,a,b,c]))))));
cc4=Vec(cc);cs4=Vec(cs);
}
{
for(i=1,#cells4,my(t0=cells4[i][1],z0=cells4[i][2],found=0);
 for(k=0,200,my(tt=t0+27*(k+3^6),t=tt+O(3^400),rhs=subst(dOrig,x,t),z=0);
  if(!issquare(rhs,&z),next);if(valuation(z-z0,3)<3,z=-z);if(valuation(z-z0,3)<3,next);
  my(Q=knownEven(t,z),use=select(j->eq4(Q,cs4[j]),vector(64,j,j)));
  if(#use!=1,error("reference matching",use));print("CELL ",[t0,z0,cc4[use[1]]]);found=1;break);
 if(!found,error("unknown lift ",cells4[i])));
}
