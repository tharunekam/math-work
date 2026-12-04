\\ The only finite controls on E0 above the existing 21 genus-two directions.
tAllCt=[-1,0,1,-2,2,-1/2,1/2,4,-1/7,8/5,-8/9,12,15/11,-20/11,-22,-34/21,38/27,-34/43,52/17,-106/5,129/76];
ctControlTs=select(t->#nfroots(pairnf,x^2-subst(Vpair,x,3*t)),tAllCt);
if(ctControlTs!=[0,-8/9,129/76],error("unexpected untwisted control"));
ctdat=[0,1,recV,1,eNorm];
ctP=concat([Bnorm],vector(#ctControlTs,i,my(t=3*ctControlTs[i],w=nfroots(pairnf,x^2-subst(Vpair,x,t))[1]);if(t,onNext(ctdat,1/t,w/t^2),[2*w,polcoef(recV,3)+polcoef(recV,1)*w])));
for(i=1,#ctP,if(!ellisoncurve(eNorm,ctP[i]),error("control off E0")));
ctPts=vector(2^#ctP,k,my(t=[0]);for(i=1,#ctP,if(bittest(k-1,i-1),t=elladd(eNorm,t,ctP[i])));t);
ctQuart(k)={my(P=ctPts[k+1],A=eNorm.a2,D=eNorm.a4,u=P[1],v=P[2]);return(x^4-2*(A+3*u)*x^2-8*v*x+(A+u)^2-4*(D+A*u+u^2));}
print("UNTWISTED DIRECTIONS ",ctControlTs);
