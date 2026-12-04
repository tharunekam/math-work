\\ Exact images of the two positive seed rows and rational torsion at two split primes.
a=721; B=142274; c=Mod(C,C^3-a);d=B/a-2; A=-27-6*d;b0=54+18*d+d^2;
E=ellinit([0,0,0,A,b0]);T=[3,d];print("flex 3T=",ellmul(E,T,3));
{for(j=1,2,
  my(L=if(j==1,[2,9,33],[15,16,34]),x=L[1]*L[2]/L[3],y=2*L[1]^3+a-x^3,z=x/c,u=z+1/z,h=(y/a)*(z+1)/z^2);
  my(P=[d/(u+2)+3,d*h/(u+2)^2]);
  if(y^2!=x^6+B*x^3+a^2||!ellisoncurve(E,P),error("invalid point or lift"));
  if(u^3-3*u!=x^3/a+a/x^3,error("invalid rational invariant"));
  print("roots ",L," x ",x," y ",y," signed-y row bases ",[(y-a+x^3)/2,(-y-a+x^3)/2]," Pi ",lift(u^3-3*u));
);}
for(i=1,2,my(p=[73,79][i]);print("split p ",p," #E=",ellcard(ellinit([0,0,0,A,b0]*Mod(1,p)))," c roots=",polrootsmod(X^3-a,p)));
quit;
