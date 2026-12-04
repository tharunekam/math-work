monic(u)=u/pollead(u);
addD(P,Q,f)={
  my(u1=P[1],v1=P[2],u2=Q[1],v2=Q[2]);
  my(l=gcdext(u1,u2), k=gcdext(l[3],v1+v2), d=k[3]);
  my(U=monic(divrem(u1*u2,d^2)[1]));
  my(V=divrem(k[1]*l[1]*u1*v2+k[1]*l[2]*u2*v1+k[2]*(v1*v2+f),d)[1]%U);
  while(poldegree(U)>2,U=monic(divrem(f-V^2,U)[1]);V=(-V)%U);
  if((f-V^2)%U!=0,error("invalid Mumford pair"));
  [U,V%U];
}
mulD(P,n,f,p)={
  my(R=[Mod(1,p),Mod(0,p)],T=P);
  while(n,if(n%2,R=addD(R,T,f));n=n\2;if(n,T=addD(T,T,f)));
  R;
}
scan(seed,trans,rows,k,ell,lim)={
  my(ij=[[1,2,3],[1,3,2],[2,3,1]][k], aa=rows[1][ij[2]]^3-rows[1][ij[1]]^3, bb=rows[1][ij[3]]^3-rows[1][ij[1]]^3);
  my(B=4*bb-2*aa,z=vector(2,i,rows[i][ij[1]]*rows[i][ij[2]]/rows[i][ij[3]]),w=vector(2,i,2*rows[i][ij[1]]^3+aa-z[i]^3));
  for(i=1,2,if(w[i]^2!=z[i]^6+B*z[i]^3+aa^2,error("off curve")));
  my(q=0,nq=0,first=[],second=[]);
  forprime(p=7,lim,
    if(p==ell || aa*bb*(aa-bb)%p==0,next);
    my(f=Mod(1,p)*(x^6+B*x^3+aa^2),roots=polrootsmod(f,p));
    if(q && (!#roots || #second),next);
    my(n=subst(hyperellcharpoly(f),x,1));
    if(n%ell,if(!q,q=p;nq=n);if(#second,break);next);
    if(!#roots || valuation(n,ell)!=1 || denominator(z[1])%p==0 || denominator(z[2])%p==0,next);
    my(alpha=0,chosen=0);
    for(i=1,#roots,if(roots[i]!=z[1]&&roots[i]!=z[2],alpha=roots[i];chosen=1;break));
    if(!chosen,next);
    my(h=simplify(subst(f,x,alpha+1/x)*x^6),id=[Mod(1,p),Mod(0,p)],base=[Mod(1,p)*x,Mod(-1,p)]);
    my(T=vector(2,i,my(X=1/(Mod(z[i],p)-alpha),Y=Mod(w[i],p)*X^3,D=addD([Mod(1,p)*x-X,Y],base,h));mulD(D,n/ell,h,p)));
    for(i=1,2,if(mulD(T[i],ell,h,p)!=id,error("order")));
    my(row=[]);
    if(T[1]==id,if(T[2]!=id,row=[0,1]),for(j=0,ell-1,if(mulD(T[1],j,h,p)==T[2],row=[1,j];break));if(!#row,error("noncyclic")));
    if(!#row,next);
    my(rec=[p,n,lift(alpha),row]);
    if(!#first,first=rec;next);
    if(first[4]!=row,second=rec;if(q,break));
  );
  print([seed,trans,k,ell,[q,nq],first,second]);
}
read("runs.gp");
