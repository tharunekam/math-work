\\ Run: gp -fq, read("rank-sieve.gp"), w77RatioSieve(1,5,97)
w77RatioFlexFree(u,v,p,N)={
  my(a=Mod(u^3+v^3,p), b=Mod(u+v,p), n=Mod(N,p));
  for(x=0,p-1,for(y=0,p-1,
    if(a*x^3-y^3-b*x+y-n==0 && 3*a*x*y*(b*x-y+3*n)-a*x+b^2*y==0,return(0))));
  for(y=0,p-1,if(a-y^3==0 && 3*a*y*(b-y)==0,return(0)));
  return(1);
}
w77RatioReduce(P,p)={
  if(#P==1 || denominator(P[1])%p==0,return([0]));
  return([Mod(P[1],p),Mod(P[2],p)]);
}
w77RatioSieve(u,v,cap=199,N=210768,effort=0)={
  my(a=u^3+v^3,b=u+v,f=a*x^3-y^3-b*x+y-N);
  my(E=ellinit(ellfromeqn(f)),R=ellrank(E,effort),T=elltors(E),V,C=List());
  if(!E.disc,error("singular Jacobian"));
  print(["source",u,v,E[1..5],E.disc,R,T]);
  if(#R[4]!=R[2],return(["basis unavailable",u,v,R[1..2],#R[4]]));
  V=if(#R[4],ellsaturation(E,R[4],5),[]);
  print(["saturated",V]);
  V=concat(V,T[3]);
  forprime(p=5,cap,
    if((a*b*N*E.disc)%p==0,next());
    if(((4*a-4*b^3-27*a*N^2)^2-432*a*b^3*N^2)%p==0,next());
    my(Ep=ellinit(E[1..5],p),m=ellcard(Ep));
    if(m%3 || m%9==0,next());
    my(W=vector(#V,i,w77RatioReduce(V[i],p)));
    if(sum(i=1,#W,!ellisoncurve(Ep,W[i])),error("point reduction"));
    my(K=vector(#W,i,ellmul(Ep,W[i],m/3)));
    if(sum(i=1,#K,K[i]!=[0]),next());
    listput(C,p);
    if(w77RatioFlexFree(u,v,p,N),return(["excluded",u,v,p,m,W,K,Vec(C)]))
  );
  return(["unresolved",u,v,Vec(C)])
}
