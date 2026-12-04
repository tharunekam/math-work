A=39331;B=980317;C=191611;d=A*B*C;
{for(i=1,3,my(p=[19,43,61][i]);print("trace ",p," ",vector(4,j,ellap(ellinit([0,0,0,0,[-432*A^2,-432*B^2,-432*C^2,16*d^2][j]]),p))));}
{foreach([A,B,C],b,my(E=ellinit([0,0,0,0,-432*b^2]),rk=ellrank(E));print("source ",b," rank interval ",rk[1..2]," torsion ",elltors(E)[1]));}
r='x;s='y;h=(s^3-r^3)/(s^3-1);k=h/r^3;u=(r^3-1)/A;v=(s^3-1)/B;w=(s^3-r^3)/C;
if(h*(1-h)!=d*u*w/(B^3*v^2)||k*(1-k)!=h*(1-h)*s^3/r^6,error("weighted maps"));
if(8*d*(k-h)!=-8*(A*C)^2*u*w/(r^3*v),error("cubed offset"));
if(8*d*h/(8*A*C^2)!=w/v||8*d*k/(8*A*C^2)!=w/(v*r^3),error("classes"));
if(subst(subst(h,'x,1/'x),'y,1/'y)!=k,error("reciprocal symmetry"));
print("verified all four general projection, common-class and inversion identities");
print("class and flex rational support ",apply(n->factor(n),[8*A*C^2,8*d]));
quit;
