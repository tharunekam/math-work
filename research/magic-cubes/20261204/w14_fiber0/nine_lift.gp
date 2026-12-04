seeds=[[-1, 1, [628987, 285254, 228705]], [-1, 1, [-628987, -285254, -228705]], [-1, 1, [-3259, -1478, -1185]], [0, 0, [122743, 126701, 42479]]];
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
 foreach(seeds,se,if([m,n]!=se[1..2],next);my(v=se[3],ga=sum(i=1,3,L[i]*v[i]),eta=beta*ga^3,z=nfeltnorm(B,ga),la=polcoef(lift(eta),2)/polcoef(lift(th),2),u=polcoef(lift(eta-la*th),0)/A,vv=-la/A);
 if(denominator(u)!=1||denominator(vv)!=1,error("nonintegral binary roots"));
 if(subst(F,x,u/vv)*vv^3!=z^3,error("first lift"));
 my(xx=74752*u+15667*vv,yy=-39397*u+19169*vv,M=59341471,aa=1301,bb=-6970,dd=40553049143649259,kk=2050153887,gg=gcd([xx,yy,z]));
 xx/=gg;yy/=gg;z/=gg;if(z<0,xx=-xx;yy=-yy;z=-z);
 if(bb*(xx^3+yy^3)+3*(aa-bb)*xx^2*yy-3*aa*xx*yy^2!=kk*z^3,error("binary cubic lift"));
 print("EISEN ",[xx,yy,z]);my(om=Mod('w,'w^2+'w+1),al=(aa+bb*om)*(xx+yy*om)^3,ss=polcoef(lift(al),0),tt=polcoef(lift(al),1));
 if(M*tt!=3*dd*z^3,error("Eisenstein lift"));my(X=4*M*(xx^2-xx*yy+yy^2)/z^2,Y=4*M*(2*ss-tt)/z^3,beta0=-432*dd^2);
 if(Y^2!=X^3+beta0,error("dual not on curve"));my(WW=[(X+4*beta0/X^2)/9,Y*(1-8*beta0/X^3)/27]);if(WW[2]^2!=WW[1]^3+16*dd^2,error("weighted equation"));
 print("DUAL ",[X,Y]);print("WEIGHTED ",WW);
 );
));}
quit;
