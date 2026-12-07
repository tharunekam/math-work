w77CanonicalClass(n,r,p) = {
  my(A=Mod(6*r^2-2,p),N=Mod(24*n,p));
  for(k=0,p-1,my(j=Mod(k,p),zs=polrootsmod('x^3-'x+2*j^3+A*j-N,p));for(l=1,#zs,
    my(z=zs[l],v=3*z^2-1);if(v==0,next);
    my(t=-(6*j^2+A)/v,q=6*j+3*z*t^2);if(q==0,next);
    my(h=6*z*t,h2=3*z,a=h2^2-4*v,b=2*h*h2-12*t*v);
    my(c=h^2+2*q*h2-12*t^2*v,d=2*q*h-4*(t^3+2)*v);
    my(B=d*b-4*q^2*a,C=q^2*b^2+a*d^2-4*q^2*a*c);
    my(X=d^2/(4*q^2)-c,Y=(-d*X-2*q^2*b)/(2*q));
    my(aa=6*A,bb=-2*A^3-27*N^2+4);
    if(B-c^2/3!=16*aa || C-B*c/3+2*c^3/27!=64*bb,error("inconsistent canonical Jacobian"));
    my(U=(X+c/3)/4,V=Y/8);if(V^2!=U^3+aa*U+bb,error("canonical class off curve"));
    return([U,V])));
  [];
}
w77DiffOriented(n,r,pmax=997,effort=0) = {
  my(A=6*r^2-2,N=24*n,short=ellinit([6*A,-2*A^3-27*N^2+4]),v,E=ellminimalmodel(short,&v),R=ellrank(E,effort),G=R[4]);
  if(R[2]!=#G,print(["rank-open",n,r,E[1..5],R[1],R[2],#G]);return());
  if(#G,G=ellsaturation(E,G,4));
  my(T=w77Torsion(E),size=3^#G*#T,points=vector(size),keep=vector(size,i,1),trace=List());
  for(k=0,3^#G-1,
    my(Q=[0],t=k);for(h=1,#G,Q=elladd(E,Q,ellmul(E,G[h],t%3));t=t\3);
    for(h=1,#T,points[k*#T+h]=ellchangepointinv(elladd(E,Q,T[h]),v)));
  my(left=size);
  forprime(p=5,pmax,
    if(short.disc%p==0,next);
    my(Ep=ellinit(short[1..5],p),D=w77GroupData(Ep),before=left);
    if(D[1]%3,next);
    my(f=w77FlexFast(n,r,p),K=if(f,[0],w77CanonicalClass(n,r,p)));
    if(#K && w77InThird(Ep,K,D)!=f,error("canonical class not consistent with flex test"));
    for(k=1,size,if(keep[k],my(P=w77Reduce(points[k],p));
      my(ok=if(#K,w77InThird(Ep,ellsub(Ep,P,K),D),!w77InThird(Ep,P,D)));
      if(!ok,keep[k]=0;left--)));
    if(left<before,listput(trace,[p,f,left]));
    if(!left,break));
  print(["oriented",n,r,E[1..5],R[2],#T,size,left,Vec(trace)]);
  if(left && left<=4,for(k=1,size,if(keep[k],print(["candidate-class",n,r,k,points[k]]))));
}
