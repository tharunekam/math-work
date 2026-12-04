\\ Use the original chart on the known first cover and the two point files on the other covers.
newData(m)={my(j=mask7(m)/sj^2,u=ex*subst(lift(j),x,kred),d=u/norm(u));
 my(A=matrix(3,3,i,k,lin7(d*rr7^(i+k-2))),B=matrix(3,3,i,k,-polcoef(lift(d*rr7^(i+k-2)),1)/c17));
 if(!matdet(A)||norm(d)*norm(u)^2!=1,error("ternary degeneracy"));return([A,B,d,u]);}
newPair(F1,F2,F3,s1,s3)={my(mi=13860996,om=8404992,mj=bitxor(mi,om),ev=(matchBits(mi)+matchBits(om)+matchBits(mj))/2);if(denominator(ev)!=1,error("matching parity"));
 my(j0=prod(i=1,29,jx[i]^ev[i])/(s1*s3),uu=ex*subst(lift(j0),x,kred),mm=uu/norm(uu)*F1[4]*F2[4]*F3[4]);
 if(mm^2!=F1[2]*F2[2]*F3[2]||F1[5..7]!=F2[5..7]||F1[5..7]!=F3[5..7],error("Fisher exact cube algebra"));
 my(phi=F1[5],P=matrix(3,3,k,j,polcoef(lift(phi^(j-1)),k-1)),t=F1[8],S=F2[2]*F3[2]*F1[3]/mm,
 qc=vector(3,j,my(b=polcoef(S,j-1,t),c=P^-1*Col(vector(3,k,polcoef(lift(b),k-1))));if(b!=sum(k=1,3,c[k]*phi^(k-1)),error("coefficient conversion"));c[3]),
 a2=polcoef(F2[1],4,t),cf=vector(5,j,polcoef(F1[1],j-1,t)));
 if(!a2||!qc[3],error("singular parameter choice"));return([cf,a2,qc]);}
