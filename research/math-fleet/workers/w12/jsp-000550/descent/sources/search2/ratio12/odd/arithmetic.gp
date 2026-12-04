\\ Coordinate arithmetic on a generic degree-two Mumford chart of the even sextic.
dOrig=9*x^6+192*x^5-600*x^3+192*x+1296;
initEven(c)={cEven=c;fEven=simplify(x^6*subst(dOrig,x,c+1/x));}
rmodEven(V,U)={my(a=polcoef(U,1),b=polcoef(U,0),ax=0,bx=0);forstep(j=poldegree(V),0,-1,my(cc=polcoef(V,j),newa=bx-ax*a);bx=cc-ax*b;ax=newa);return(ax*x+bx);}
divEven(A,B,n)={my(Q=0,j=poldegree(B));forstep(i=n,0,-1,my(c=polcoef(A,i+j)/polcoef(B,j));Q+=c*x^i;A-=c*x^i*B);return(Q);}
invEven(V,U)={my(W=rmodEven(V,U),a=polcoef(W,1),b=polcoef(W,0),c=polcoef(U,1),d=polcoef(U,0),res=b*(b-a*c)+a^2*d);return((b-a*c-a*x)/res);}
redEven(U,V)={my(A=divEven(V^2-fEven,U,2),Q=A/polcoef(A,2));return([Q,-rmodEven(V,Q)]);}
sumEven(A,B)={my(U=A[1]*B[1],delta=rmodEven((B[2]-A[2])*invEven(A[1],B[1]),B[1]),V=A[2]+A[1]*delta);return(redEven(U,V));}
dblEven(A)={my(U=A[1],V=A[2],R=divEven(fEven-V^2,U,4),T=rmodEven(R*invEven(2*V,U),U));return(redEven(U^2,V+U*T));}
negEven(A)=[A[1],-A[2]];
multEven(A,n)={my(T=A);forstep(i=logint(n,2)-1,0,-1,T=dblEven(T);if(bittest(n,i),T=sumEven(T,A)));return(T);}
pairEven(x1,y1,x2,y2,rep)={my(u=(x-x1)*(x-x2),s=if(rep,subst(deriv(fEven),x,x1)/(2*y1),(y2-y1)/(x2-x1)));return([u,y1+s*(x-x1)]);}
knownEven(t,z)={my(s=1/(t-cEven));return(pairEven(s,z*s^3,0,-3,0));}
infEven()=pairEven(0,-3,0,-3,1);
rawEven(A,B)={my(a=A[1],b=B[1],u=A[2],v=B[2],e=gcdext(a,b),h=gcdext(e[3],u+v),d=h[3]);my(U=a*b/d^2,V=(h[1]*(e[1]*a*v+e[2]*b*u)+h[2]*(u*v+fEven))/d%U);
 if(poldegree(U)==0,return([1,0]));if(poldegree(U)==2,return([U/pollead(U),V]));return(redEven(U,V));}
rawMult(A,n)={my(B=[1,0]);while(n,if(n%2,B=rawEven(B,A));n>>=1;if(n,A=rawEven(A,A)));return(B);}
pedEven(A)=[polcoef(A[1],1),polcoef(A[1],0),polcoef(A[2],1),polcoef(A[2],0)];
