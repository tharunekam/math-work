fisherData(m,pts)={my(M=rawData(m),h=Col(vector(3,i,nfbasistoalg(pairnf,Col(pts[i])))),A=M[1],B=M[2],alpha=M[3],u=M[4],I=matid(3),ec=rd7[5],t=varhigher("T"),k=1);
 if(h~*A*h,error("conic witness"));while(!h[k],k++);my(ii=select(j->j!=k,[1,2,3]),l=I[,ii[1]]*t+I[,ii[2]],z=(l~*A*l)*h-2*(h~*A*l)*l,g=z~*B*z,
   a=polcoef(g,4,t),b=polcoef(g,3,t),c=polcoef(g,2,t),d=polcoef(g,1,t),e=polcoef(g,0,t),Inv=12*a*e-3*b*d+c^2,J=72*a*c*e+9*b*c*d-27*a*d^2-27*b^2*e-2*c^3,
   E1=ellinit([0,0,0,-27*Inv,-27*J],pairnf),s=(E1.c6/ec.c6)/(E1.c4/ec.c4),lam0,lam);
 if(!nfeltissquare(pairnf,s,&lam0),error("invalid scaling"));lam=nfbasistoalg(pairnf,lam0);g/=s;a/=s;b/=s;c/=s;d/=s;e/=s;Inv/=s^2;J/=s^3;
 my(phi=-(rv7+ec.a2/3)/3,he=(3*b^2-8*a*c)*t^4+4*(b*c-6*a*d)*t^3+2*(2*c^2-24*a*e-3*b*d)*t^2+4*(c*d-6*b*e)*t+3*d^2-8*c*e,
 GG=(4*phi*g+he)/3,zz=polcoef(GG,4,t),HH=deriv(deriv(GG,t),t)/12+2*(Inv-phi^2)/9,
 hi=sum(i=1,3,polcoef(z[i],2,t)*rr7^(i-1)),w=2*hi/(3*lam));
 if(phi^3-3*Inv*phi+J||HH^2!=zz*GG,error("Fisher cubic or covariant identity"));
 if(zz!=alpha*w^2,error("explicit cubic-invariant square multiplier"));
 return([g,zz,HH,w,phi,Inv,J,t]);}
