\\ Read search/fibers.gp and research/fixed-difference/three-sieve.gp first.
w77FlexFast(n,r,p) = {
  my(A=Mod(6*r^2-2,p),N=Mod(24*n,p),t='x);
  if(N==0 || A^3+2==0,return(1));
  my(B=t^4+4*t+2*A*(t^3+1),U=polrootsmod((t-A)*B^2-54*N^2*t^3*(t^3+2),p));
  for(i=1,#U,if(U[i]!=0,return(1)));
  if(A!=0,return(0));
  #polrootsmod(t^3-t-N,p)>0;
}
w77GroupData(E) = {
  my(D=ellgroup(E),d1=if(#D,D[1],1),d2=if(#D==2,D[2],1));
  my(a=valuation(d1,3),b=valuation(d2,3),P=if(b && a>b,ellgenerators(E)[1],[0]));
  [d1,d2,P];
}
w77InThird(E,Q,data) = {
  my(d1=data[1],d2=data[2],P=data[3]);
  if(d1%3 || #Q==1,return(1));
  if(#ellmul(E,Q,d1/3)>1,return(0));
  if(#P==1,return(1));
  ellweilpairing(E,P,Q,d1)^(d2/3)==1;
}
w77ClassFast(n,r,p,E) = {
  my(A=Mod(6*r^2-2,p),N=Mod(24*n,p));
  for(k=0,p-1,my(j=Mod(k,p),zs=polrootsmod('x^3-'x+2*j^3+A*j-N,p));for(l=1,#zs,
    my(z=zs[l],v=3*z^2-1);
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
    my(us=if(Ec.c4!=0,polrootsmod('x^4 - E.c4/Ec.c4,p),polrootsmod('x^6-E.c6/Ec.c6,p)));
    for(i=1,#us,my(u=us[i]);
      if(u^4*Ec.c4==E.c4 && u^6*Ec.c6==E.c6,
        my(xx=u^2*shortX-E.b2/12,yy=u^3*Y-(E.a1*xx+E.a3)/2);
        if(!ellisoncurve(E,[xx,yy]),error("bad model isomorphism"));
        listput(out,[xx,yy])));
    if(#out==0,error("Jacobian models are not isomorphic at good prime"));
    return(Vec(out))));
  [];
}
w77DiffFast(n,r,pmax=997,effort=0,fine=1) = {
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
    my(flex=w77FlexFast(n,r,p),Ep=ellinit(E[1..5],p),before=left);
    if(ellcard(Ep)%3,
      if(!flex,error("good cubic must have a flex when tripling is bijective"));next);
    my(D=w77GroupData(Ep),classes=[]);
    if(fine && !flex && D[2]%3==0,classes=w77ClassFast(n,r,p,Ep));
    for(k=1,size,if(keep[k],
      my(Q=w77Reduce(points[k],p),in3=w77InThird(Ep,Q,D));
      my(ok=(in3==flex));
      if(ok && #classes,ok=0;for(h=1,#classes,if(w77InThird(Ep,ellsub(Ep,Q,classes[h]),D),ok=1;break)));
      if(!ok,keep[k]=0;left--)));
    if(left<before,listput(trace,[p,flex,left]));
    if(!left,break));
  print(["difference",n,r,E[1..5],R[2],#T,size,left,Vec(trace)]);
}

w77DiffFastAudit(n,lo,hi,pmax=137) = {
  my(curves=0,points=0,unequal=0);
  for(r=lo,hi,my(A=6*r^2-2,N=24*n,F=2*x^3+y^3+A*x-y-N,E0=ellinit(ellfromeqn(F)),E=ellminimalmodel(E0));
    forprime(p=5,pmax,if(E0.disc%p==0,next);
      my(f=w77FlexFast(n,r,p),E1=ellinit(E[1..5],p),D=w77GroupData(E1),S=w77Thirds(E1,p));
      if(f!=w77FlexMod(n,r,p),error("flex mismatch at ",[n,r,p]));
      if(D[2]%3==0 && !f,
        my(L=w77ClassImages(n,r,p,E1),R=w77ClassFast(n,r,p,E1));
        if(#L!=#R,error("different class-orbit sizes"));
        for(i=1,#L,my(found=0);for(j=1,#R,if(w77InThird(E1,ellsub(E1,L[i],R[j]),D),found=1;break));
          if(!found,error("different class orbits at ",[n,r,p]))));
      if(#D[3]>1,unequal++);
      for(k=0,p-1,my(xs=Mod(k,p),ys=ellordinate(E1,xs));
        for(i=1,#ys,my(Q=[xs,ys[i]]);points++;
          if(w77InThird(E1,Q,D)!=mapisdefined(S,w77PointKey(Q,p)),error("tripling mismatch at ",[n,r,p,Q,D]))));
      curves++));
  print(["fast-audit",n,lo,hi,pmax,curves,points,unequal]);
}
