\\ Run with PARI/GP 2.15.4 using gp -q. This independently recomputes the global rank bound.
{
  my(j=-19,N=210768,E=ellinit([-36*j^2,216*j^3*(N-2*j^3+2*j)]),R=ellrank(E));
  my(P=[2984731647883206/361555677025,104251033206856664329896/217401620816747375]);
  if(!ellisoncurve(E,P)||R[2]!=1,error("point or rank upper bound"));
  print(["rank",R[1],R[2],"torsion",elltors(E)[1]]);
  my(W=ellsaturation(E,R[4],6));
  if(#W!=1||valuation(W[1][1],5)>=0,error("independent saturation at 3"));
  print(["saturation-to",6,"x5",valuation(W[1][1],5)]);
  my(primes=[5,7,11],cards=[3,8,9]);
  for(i=1,3,
    my(p=primes[i],Ep=ellinit([Mod(E.a4,p),Mod(E.a6,p)]));
    if(E.disc%p==0||ellcard(Ep)!=cards[i],error("bad reduction count"));
    print(["order",p,ellcard(Ep)])
  );
  my(E11=ellinit([Mod(E.a4,11),Mod(E.a6,11)]),G11=Mod(1,11)*P);
  if(lift(G11)!=[3,3]||lift(ellmul(E11,G11,3))!=[1,2],error("3-saturation witness"));
  if(valuation(P[1],5)>=0,error("non-integral abscissa"));
  print(["verified",-19,"rank-upper",1,"nontriple-mod-11","all-rational-points-reduce-to-O-mod-5"])
}
quit
