\\ Safe whole-group good reduction sieve for the raw integral model E_j.
\\ Supply R=ellrank(E) or leave R omitted. The derivative and discriminant
\\ are checked on the actual raw model, so an integral (X,Y) stays affine.
w77GoodSweep(n,j,limit=199,satCap=61,R=0)={
  my(A=24*n-2*j^3+2*j,E=ellinit([-36*j^2,216*j^3*A]));
  if(j==0,error("nonzero j required"));
  if(R==0,R=ellrank(E));
  my(V=R[4],T=elltors(E));
  if(R[2]!=#V,return(["basis-unavailable",j,R[1],R[2],#V]));
  if(T[1]!=1,return(["torsion-present",j,T[1]]));
  if(#V==0,return(["rank-zero",j]));
  my(D=0);
  for(i=1,#V,if(!ellisoncurve(E,V[i]),error("basis on different model"));D=gcd(D,denominator(V[i][1])));
  if(D==1,return(["no-common-denominator",j]));
  my(all=List(),maxB=0);
  forprime(p=3,limit,
    if(D%p==0 && E.disc%p,
      my(ord=ellcard(ellinit([Mod(E.a4,p),Mod(E.a6,p)])),B=if(ord==1,2,vecmax(factor(ord)[,1])+1));
      if(B<=satCap,listput(all,[p,ord,B]);maxB=max(maxB,B))
    )
  );
  if(!#all,return(["no-audited-prime",j]));
  my(W=ellsaturation(E,V,maxB));
  for(i=1,#all,
    my(p=all[i][1],k=1);
    for(t=1,#W,if(valuation(W[t][1],p)>=0,k=0;break));
    if(k,return(["good-exclusion",j,R[1],R[2],T[1],p,all[i][2],maxB,vector(#W,t,[Str(W[t][1]),Str(W[t][2])])]))
  );
  ["saturation-open",j,Vec(all),maxB];
};
