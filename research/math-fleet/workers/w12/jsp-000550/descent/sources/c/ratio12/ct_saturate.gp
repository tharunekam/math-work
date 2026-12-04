ctHalf(P)={if(#P==1,return([0]));my(A=eNorm.a2,D=eNorm.a4,u=P[1],v=P[2],f=x^4-2*(A+3*u)*x^2-8*v*x+(A+u)^2-4*(D+A*u+u^2),r=nfroots(pairnf,f));if(!#r,return([]));if(#r!=1,error("rational two-torsion"));my(l=r[1],xx=(l^2-A-u)/2,Q=[xx,l*(xx-u)-v]);if(!ellisoncurve(eNorm,Q)||ellmul(eNorm,Q,2)!=P,error("incorrect half"));return(Q);}
ctBuild()=ctPts=vector(2^#ctP,k,my(t=[0]);for(i=1,#ctP,if(bittest(k-1,i-1),t=elladd(eNorm,t,ctP[i])));t);

ctOriginalHalf=vector(15,k,ctHalf(ctPts[k+1]));
if(select(k->#ctOriginalHalf[k],[1..15])!=[2,5,7,8,10,13,15],error("original Kummer kernel differs"));
ctP=[Bnorm,ctOriginalHalf[2],ctOriginalHalf[5],ctOriginalHalf[8]];
ctBuild();
if(vecmax(vector(15,k,#ctHalf(ctPts[k+1]))),error("new subgroup not two-saturated"));
print("TWO-SATURATION ",[[2,5,7,8,10,13,15],[2,5,8],4]);
