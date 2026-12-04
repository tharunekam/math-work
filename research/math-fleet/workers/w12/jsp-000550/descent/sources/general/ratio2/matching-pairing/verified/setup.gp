rr7=Mod(x,rsmall); base15=Mod(y,pairpoly);
rel7(v)=subst(lift(v),x,rr7+abs45[3]*base15);
rd7=qtwo[2];rv7=-(rel7(bigroot45)+rd7[1]*polcoef(Vpair,3)+2*rd7[1]^2)/rd7[2];
if(absm45(rv7)!=-(bigroot45+to45(rd7[1]*polcoef(Vpair,3)+2*rd7[1]^2))/to45(rd7[2]),error("relative/absolute mismatch"));
c17=polcoef(lift(rv7),1);c27=polcoef(lift(rv7),2);
lin7(v)=c17*polcoef(lift(v),2)-c27*polcoef(lift(v),1);
mask7(m)={my(v=lift(Mod(jb,2)*Col(vector(24,i,bittest(m,i-1)))));return(prod(i=1,29,if(v[i],jx[i],1)));}
rawData(m)={my(u=subst(lift(mask7(m)),x,kred),d=u/norm(u),
 A=matrix(3,3,i,j,lin7(d*rr7^(i+j-2))),B=matrix(3,3,i,j,-polcoef(lift(d*rr7^(i+j-2)),1)/c17));
 if(!c17||!matdet(A)||norm(d)*norm(u)^2!=1,error("descent coefficients"));return([A,B,d,u]);}
