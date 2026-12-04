CTt=varhigher("CTt",x);
homEval(g,a,c,t,n)={my(q=0);for(j=0,n,q+=polcoef(g,j,t)*a^j*c^(n-j));return(q);}
changeFisher(F,U)={my(t=CTt,old=F[8]);F[1]=sum(j=0,4,polcoef(F[1],j,old)*t^j);F[3]=sum(j=0,2,polcoef(F[3],j,old)*t^j);F[8]=t;my(a=U[1,1],b=U[1,2],c=U[2,1],d=U[2,2],det=matdet(U),g=homEval(F[1],a*t+b,c*t+d,t,4)/det^2,
 A=polcoef(g,4,t),B=polcoef(g,3,t),C=polcoef(g,2,t),D=polcoef(g,1,t),E=polcoef(g,0,t),I=12*A*E-3*B*D+C^2,
 J=72*A*C*E+9*B*C*D-27*A*D^2-27*B^2*E-2*C^3,phi=F[5],he=(3*B^2-8*A*C)*t^4+4*(B*C-6*A*D)*t^3+2*(2*C^2-24*A*E-3*B*D)*t^2+4*(C*D-6*B*E)*t+3*D^2-8*C*E,
 GG=(4*phi*g+he)/3,z=polcoef(GG,4,t),H=deriv(deriv(GG,t),t)/12+2*(I-phi^2)/9,w=F[4]*homEval(F[3],a,c,t,2)/(det*F[2]));
 if(F[6]!=I||F[7]!=J||H^2!=z*GG||z*F[4]^2!=F[2]*w^2,error("normalized chart change failed ",[F[6]==I,F[7]==J,H^2==z*GG,z*F[4]^2==F[2]*w^2,poldegree(g,t),poldegree(F[1],t)]));return([g,z,H,w,phi,I,J,t]);}
