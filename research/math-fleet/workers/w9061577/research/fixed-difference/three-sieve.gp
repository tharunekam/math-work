\\ Load search/fibers.gp first for w77Torsion.
w77FlexMod(n,r,p) = {
  my(A=(6*r^2-2)%p,N=24*n%p);
  if((A^3+2)%p==0,return(1));
  for(j=0,p-1,for(z=0,p-1,
    if((2*j^3+z^3+A*j-z-N)%p==0 &&
       (6*A*j^2*z-6*j*z^2-18*N*j*z-2*j-A^2*z)%p==0,return(1))));
  0;
}
w77PointKey(P,p) = if(#P==1,0,1+p*lift(P[1])+lift(P[2]));
w77Reduce(P,p) = {
  if(#P==1 || denominator(P[1])%p==0,return([0]));
  [Mod(P[1],p),Mod(P[2],p)];
}
w77Thirds(E,p) = {
  my(S=Map());mapput(S,0,1);
  for(k=0,p-1,my(x0=Mod(k,p),ys=ellordinate(E,x0));
    for(i=1,#ys,mapput(S,w77PointKey(ellmul(E,[x0,ys[i]],3),p),1)));
  S;
}
w77ClassImages(n,r,p,E) = {
  my(A=Mod(6*r^2-2,p),N=Mod(24*n,p));
  for(k=0,p-1,for(l=0,p-1,
    my(j=Mod(k,p),z=Mod(l,p),v=3*z^2-1);
    if(2*j^3+z^3+A*j-z-N!=0 || v==0,next);
    my(t=-(6*j^2+A)/v,q=6*j+3*z*t^2);
    if(q==0,next);
    my(h=6*z*t,h2=3*z,a=h2^2-4*v,b=2*h*h2-12*t*v);
    my(c=h^2+2*q*h2-12*t^2*v,d=2*q*h-4*(t^3+2)*v);
    my(B=d*b-4*q^2*a,C=q^2*b^2+a*d^2-4*q^2*a*c);
    my(X=d^2/(4*q^2)-c,Y=(-d*X-2*q^2*b)/(2*q));
    my(Ec=ellinit([0,c,0,B,C]),out=List());
    if(!ellisoncurve(Ec,[X,Y]),error("quartic tangent image off curve"));
    my(shortX=X+Ec.b2/12);
    for(i=1,p-1,my(u=Mod(i,p));
      if(u^4*Ec.c4==E.c4 && u^6*Ec.c6==E.c6,
        my(xx=u^2*shortX-E.b2/12,yy=u^3*Y-(E.a1*xx+E.a3)/2);
        if(!ellisoncurve(E,[xx,yy]),error("bad model isomorphism"));
        listput(out,[xx,yy])));
    if(#out==0,error("Jacobian models are not isomorphic at good prime"));
    return(Vec(out))));
  [];
}
w77DiffSieve(n,r,pmax=137,effort=0,fine=0) = {
  my(A=6*r^2-2,N=24*n,F=2*x^3+y^3+A*x-y-N);
  my(E0=ellinit(ellfromeqn(F)),E=ellminimalmodel(E0),R=ellrank(E,effort),G=R[4]);
  if(R[2]!=#G,print(["rank-open",n,r,E[1..5],R[1],R[2],#G]);return());
  if(#G,G=ellsaturation(E,G,4));
  my(T=w77Torsion(E),size=3^#G*#T,points=vector(size),keep=vector(size,i,1),trace=List());
  for(k=0,3^#G-1,
    my(Q=[0],t=k);
    for(h=1,#G,Q=elladd(E,Q,ellmul(E,G[h],t%3));t=t\3);
    for(h=1,#T,points[k*#T+h]=elladd(E,Q,T[h])));
  my(left=size);
  forprime(p=5,pmax,
    if(E0.disc%p==0,next);
    my(flex=w77FlexMod(n,r,p),Ep=ellinit(E[1..5],p),before=left);
    if(ellcard(Ep)%3,
      if(!flex,error("good cubic must have a flex when tripling is bijective"));next);
    my(S=w77Thirds(Ep,p),classes=[]);
    if(fine && !flex && ellcard(Ep)==9*#S,classes=w77ClassImages(n,r,p,Ep));
    for(k=1,size,if(keep[k],
      my(Q=w77Reduce(points[k],p),in3=mapisdefined(S,w77PointKey(Q,p)));
      my(ok=(in3==flex));
      if(ok && #classes,ok=0;for(h=1,#classes,if(mapisdefined(S,w77PointKey(ellsub(Ep,Q,classes[h]),p)),ok=1;break)));
      if(!ok,keep[k]=0;left--)));
    if(left<before,listput(trace,[p,flex,left]));
    if(!left,break));
  print(["difference",n,r,E[1..5],R[2],#T,size,left,Vec(trace)]);
}
