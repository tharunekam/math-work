F=-4097491154*x^3-848148189*x^2+379644321*x+8965936;A=pollead(F);
R=polredbest(F,1);P=R[1];th=R[2];B=bnfinit(P,1);
idt=idealadd(B,A,A*th);sol=bnfisprincipal(B,idt,3);if(sol[1]!=[0,0,0,0]~,error("ideal nonprincipal"));
be=nfbasistoalg(B,sol[2]);if(nfeltnorm(B,be)==-A^2,be=-be);
if(nfeltnorm(B,be)!=A^2,error("wrong ideal norm"));
polycoeff(z)=polcoef(lift(th),1)*polcoef(lift(z),2)-polcoef(lift(th),2)*polcoef(lift(z),1);
{for(m=-1,1,for(n=-1,1,
 my(beta=be*B.fu[1]^m*B.fu[2]^n);
 if(nfeltnorm(B,beta)<0,beta=-beta);
 my(hh=vecmax(apply(s->sizedigit(abs(s)),Vec(numerator(lift(beta))))));
 print("unit ",[m,n]," max coefficient digits ",hh);
 default(realprecision,4*hh+256);my(NF=nfnewprec(B.nf),ev=nfeltembed(NF,beta),sv=vector(3,i,abs(ev[i])^(1/3)),mat=matdiagonal(sv)*NF[5][1],scalar=10^(hh+40));
 my(U=qflll(round(scalar*mat)),L=vector(3,j,nfbasistoalg(B,U[,j])));
 if(abs(matdet(U))!=1,error("nonunimodular"));
 my(cc=List());for(i=1,3,for(j=i,3,for(k=j,3,listput(cc,(if(i==k,1,if(i==j||j==k,3,6)))*polycoeff(beta*L[i]*L[j]*L[k])))));
 cc=Vec(cc);print("reduced ternary coefficients ",cc/content(Pol(cc)));
));}
quit;
