basisElt(v)=nfbasistoalg(pairnf,Col(v[2]))/v[1];
powerElt(v)=Mod(Polrev(v[2],y),pairpoly)/v[1];
quarticAt(cf,X,Z)=sum(j=1,5,cf[j]*X^(j-1)*Z^(5-j));

verifyCover(mask,subset,old,sc,table,nmp,mat,scale,new)={
 my(G=apply(powerElt,old),a=G[5],b=G[4],c=G[3],d=G[2],e=G[1],E=qtwo[2][5],Q=[0]);
 for(j=1,5,if(bittest(subset,j-1),Q=elladd(E,Q,apply(powerElt,table[j]))));
 if(!ellisoncurve(E,Q)||#Q!=2,error("invalid known point"));
 my(s=powerElt(sc)/3,xi=s^2*(Q[1]+E.a2/3)-c/3,eta=s^3*Q[2],la=-xi,be=la^2-4*a*e,n=2*b*la-4*a*d,m=b^2-4*a*(c-la));
 if(!eta||!be||n^2-4*m*be!=16*a*eta^2,error("pencil identity"));
 my(v=apply(basisElt,nmp),U=v[1],V=v[2],Z=v[3],C0=n/(2*be),C1=2*eta/be);
 if(!Z||U^2-a*V^2!=be*Z^2,error("plane norm point"));
 my(t=varhigher("rt",x),w=varhigher("rw",t),D=t^2-a,R0=(t^2+a)*U+2*a*t*V,R1=(t^2+a)*V+2*t*U,
   A=R0-la*Z*D,B=R0*C0+a*R1*C1-b*Z*D,C=-2*a*Z*D,h=B^2-4*A*C);
 if(poldegree(h,t)!=4||!poldisc(h,t),error("singular alternate quartic"));
 my(ww=Mod(w,w^2-h),k=ww-B,l=2*C,j=(A*l+B*k)/(2*a*Z*D),wv=(R1*l+(R0*C1+R1*C0)*k)/(2*Z*D));
 if(!l||j*l!=k^2||wv^2*l^2!=quarticAt(G,k,l),error("map to original cover"));
 my(J=2*a*j+b*k+la*l,om=2*wv,D0=U*(l+C0*k)+a*V*C1*k,D1=V*(l+C0*k)+U*C1*k,den=D0^2-a*D1^2,
  z0=Z*(J*D0-a*om*D1)/den,z1=Z*(om*D0-J*D1)/den);
 if(!den||!z1||(z0+1)/z1!=t||2*C*k/l+B!=ww,error("generic inverse map"));
 my(g0=vector(5,j,polcoef(h,j-1,t)),M=matrix(2,2,i,j,basisElt(mat[2*(i-1)+j])),u=basisElt(scale),cf=apply(basisElt,new));
 if(!u||!matdet(M)||u^2*quarticAt(g0,M[1,1]*t+M[1,2],M[2,1]*t+M[2,2])!=quarticAt(cf,t,1),error("final model"));
 my(cc=vector(5,j,nfalgtobasis(pairnf,cf[j])));if(denominator(cc)!=1,error("nonintegral coefficients"));
 print("CHECKED ",[mask,subset,vecmax(vector(5,j,vecmax(abs(cc[j]))))]);
}
