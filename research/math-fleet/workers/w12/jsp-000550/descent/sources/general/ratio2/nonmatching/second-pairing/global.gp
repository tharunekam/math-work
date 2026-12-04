mkCubic(w)={my(cf=vector(5,k,nfbasistoalg(pairnf,Col(w[k][2])/w[k][1])),a=cf[5],b=cf[4],c=cf[3],d=cf[2],e=cf[1],Inv=12*a*e-3*b*d+c^2,J=72*a*c*e+9*b*c*d-27*a*d^2-27*b^2*e-2*c^3,ec=rd7[5],E1=ellinit([0,0,0,-27*Inv,-27*J],pairnf),s=(E1.c6/ec.c6)/(E1.c4/ec.c4));
 if(!nfeltissquare(pairnf,s)||s^2*ec.c4!=E1.c4||s^3*ec.c6!=E1.c6,error("Jacobian twist"));cf/=s;Inv/=s^2;J/=s^3;a=cf[5];b=cf[4];c=cf[3];d=cf[2];e=cf[1];
 my(t=projT,g=Polrev(cf,t),phi=-(rv7+ec.a2/3)/3,he=(3*b^2-8*a*c)*t^4+4*(b*c-6*a*d)*t^3+2*(2*c^2-24*a*e-3*b*d)*t^2+4*(c*d-6*b*e)*t+3*d^2-8*c*e,GG=(4*phi*g+he)/3,zz=polcoef(GG,4,t),HH=deriv(deriv(GG,t),t)/12+2*(Inv-phi^2)/9);if(phi^3-3*Inv*phi+J||HH^2!=zz*GG,error("invalid quartic covariant"));return([g,zz,HH,0,phi,Inv,J,t]);}

mixedProduct(om,F1,F2,F3,s1,s3)={my(mi=13860996,mj=bitxor(mi,om),ev=(matchBits(mi)+matchBits(om)+matchBits(mj))/2);if(denominator(ev)!=1,error("matching parity"));
 my(j0=prod(i=1,29,jx[i]^ev[i])/(s1*s3),uu=ex*subst(lift(j0),x,kred),mm=uu/norm(uu)*F1[4]*F2[4]*F3[4]);
 if(mm^2!=F1[2]*F2[2]*F3[2]||F1[5..7]!=F2[5..7]||F1[5..7]!=F3[5..7],error("Fisher exact cube algebra"));
 my(phi=F1[5],P=matrix(3,3,k,j,polcoef(lift(phi^(j-1)),k-1)),t=F1[8],S=F2[2]*F3[2]*F1[3]/mm,
 qc=vector(3,j,my(b=polcoef(S,j-1,t),c=P^-1*Col(vector(3,k,polcoef(lift(b),k-1))));if(b!=sum(k=1,3,c[k]*phi^(k-1)),error("coefficient conversion"));c[3]),
 a2=polcoef(F2[1],4,t),cf=vector(5,j,polcoef(F1[1],j-1,t)));
 if(!a2||!qc[3],error("singular parameter choice"));return([cf,a2,qc]);}
