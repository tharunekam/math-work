matchBits(m)=lift(Mod(jb,2)*Col(vector(24,i,bittest(m,i-1))));
proveProduct(F,ms)={my(expv=(sum(i=1,3,matchBits(ms[i])))/2);if(denominator(expv)!=1,error("incompatible classes"));
 my(u=prod(i=1,29,jx[i]^expv[i]),uu=subst(lift(u),x,kred),mm=uu/norm(uu)*prod(i=1,3,F[i][4]),phi=F[1][5]);
 if(mm^2!=prod(i=1,3,F[i][2]),error("Fisher square multiplier"));if(#Set(vector(3,i,[F[i][5],F[i][6],F[i][7]]))!=1,error("incompatible invariants"));
 my(P=matrix(3,3,i,j,polcoef(lift(phi^(j-1)),i-1)),t=F[1][8],S=F[2][2]*F[3][2]*F[1][3]/mm,
 cs=P^-1*Col(vector(3,j,polcoef(lift(polcoef(S,0,t)),j-1))),gamma=0);
 for(j=0,2,my(b=polcoef(S,j,t),c=P^-1*Col(vector(3,k,polcoef(lift(b),k-1))));if(b!=sum(k=1,3,c[k]*phi^(k-1)),error("coefficient basis"));gamma+=t^j*c[3]);
 if(!gamma,error("zero Fisher quadratic"));return([mm,gamma,polcoef(F[2][1],4,t),F[1][1]]);}
