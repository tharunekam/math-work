\\ Independent root check of the full elliptic covering map, after first.gp.
Craw=sum(j=0,4,polcoef(lift(alpha*polcoef(Z^2,j,bd)),0)*bd^j);
NZ=matdet(matrix(3,3,i,j,sum(k=0,2,polcoef(lift(polcoef(Z,k,bd)*rt^(j-1)),i-1)*bd^k)));
E43=dat6[3][5];
if(norm(alpha)!=(P[2]*Q[2])^2,error("root alpha norm"));
if(sc^2*Ebas.c4!=E43.c4||sc^3*Ebas.c6!=E43.c6,error("root elliptic scaling"));
if((P[2]*Q[2]*NZ)^2!=Craw^3-E43.c4*Craw*graw^2/48-E43.c6*graw^3/864,error("root full covering map"));
if(poldegree(graw,bd)!=4||!poldisc(graw,bd),error("root nonsingular quartic"));
print("ROOT FULL ELLIPTIC COVER VERIFIED");
