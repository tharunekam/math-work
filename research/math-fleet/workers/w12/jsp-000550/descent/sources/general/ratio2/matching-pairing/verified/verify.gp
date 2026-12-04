encodeK(z)={my(v=Vecrev(lift(z)),c=denominator(v));return([c,c*v]);}
verifyCover(m,pts)={my(M=rawData(m),h=Col(vector(3,i,nfbasistoalg(pairnf,Col(pts[i])))),A=M[1],B=M[2],d=M[3],u=M[4],I=matid(3),ec=rd7[5]);
 if(!m||h==[0,0,0]~||h~*A*h,error("conic witness"));
 my(t=varhigher("T"),k=1);while(!h[k],k++);my(ii=select(j->j!=k,[1,2,3]),l=I[,ii[1]]*t+I[,ii[2]],z=(l~*A*l)*h-2*(h~*A*l)*l,g=z~*B*z);
 if(z~*A*z||poldegree(g,t)!=4||!poldisc(g,t),error("quartic"));
 my(Al=matrix(3,3,i,j,polcoef(lift(d*rr7^(i+j-2)),0)),C=z~*Al*z+polcoef(lift(rv7),0)*g);
 my(NH=matdet(matrix(3,3,i,j,sum(k=1,3,z[k]*polcoef(lift(rr7^(j+k-2)),i-1)))));
 if((NH/norm(u))^2!=C^3+ec.a2*C^2*g+ec.a4*C*g^2+ec.a6*g^3,error("elliptic map"));
 my(a=polcoef(g,4,t),b=polcoef(g,3,t),c=polcoef(g,2,t),dd=polcoef(g,1,t),e=polcoef(g,0,t),
  Inv=12*a*e-3*b*dd+c^2,J=72*a*c*e+9*b*c*dd-27*a*dd^2-27*b^2*e-2*c^3,
  E1=ellinit([0,0,0,-27*Inv,-27*J],pairnf),s=(E1.c6/ec.c6)/(E1.c4/ec.c4));
 if(E1.j!=ec.j||!nfeltissquare(pairnf,s)||s^2*ec.c4!=E1.c4||s^3*ec.c6!=E1.c6,error("Jacobian normalization"));
 print("COVER ",[m,poldegree(g,t),vector(5,i,encodeK(polcoef(g/s,i-1,t))),encodeK(Inv/s^2),encodeK(J/s^3)]);
 return(1);}
if(!verifyCover(currentMask,pointMatrix),error("verification failed"));
