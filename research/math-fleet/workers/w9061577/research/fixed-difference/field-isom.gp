\\ Recover rational plane maps using the degree-nine flex algebra over Q.
w77AffineModel(n,r) = {
  my(A=6*r^2-2,N=24*n,a=6*A,b=-2*A^3-27*N^2+4);
  [A,N,a,b];
}
w77Div3(X,a,b) = 3*X^4+6*a*X^2+12*b*X-a^2;
w77TripleFiber(X,a,b,u) = {
  my(psi=w77Div3(X,a,b),F=X^3+a*X+b,S=X^6+5*a*X^4+20*b*X^3-5*a^2*X^2-4*a*b*X-8*b^2-a^3);
  (X-u)*psi^2-8*F*S;
}
w77Embedded(Q,K,a) = {
  if(#Q==1,return([1,0,0]~));
  if(Q==K,return([0,1,0]~));
  my(x0=Q[1],u=K[1],v=K[2],t=if(x0==u,-(3*u^2+a)/(2*v),(Q[2]+v)/(x0-u)));
  [x0,t,1]~;
}
w77FlexIso(n,r,K,lim=15) = {
  my(S=w77AffineModel(n,r),A=S[1],N=S[2],a=S[3],b=S[4],u=K[1],v=K[2],s='x);
  if(v==0,error("non-two-torsion K required"));
  my(E=ellinit([a,b]));if(!ellisoncurve(E,K),error("class must be on the short model"));
  my(B=s^4+4*s+2*A*(s^3+1),fc=(s-A)*B^2-54*N^2*s^3*(s^3+2),fe=w77TripleFiber(s,a,b,u));
  my(sc=factor(fc),se=factor(fe),deg=poldegree(sc[1,1]));
  if(matsize(sc)[1]!=1 || matsize(se)[1]!=1 || deg!=9 || poldegree(se[1,1])!=9,
    print(["reducible",n,r,[sc[,1],se[,1]]]);return([]));
  my(f=sc[1,1],emb=nfisisom(se[1,1],f));
  if(type(emb)=="t_INT",print(["nonisomorphic-fields",n,r]);return([]));
  my(t=Mod(s,f),z0=-6*N*t/subst(B,s,t),j=-z0*t^2/2,Z=[j,z0,1]);
  if(2*j^3+z0^3+A*j-z0!=N,error("bad original flex"));
  for(k=1,#emb,
    my(X=Mod(emb[k],f),psi=w77Div3(X,a,b),Y=3*v*psi^2/subst(deriv(fe),s,X));
    if(Y^2!=X^3+a*X+b,error("division inverse off elliptic curve"));
    my(m2=(3*X^2+a)/(2*Y),x2=m2^2-2*X,y2=m2*(X-x2)-Y,m3=(y2-Y)/(x2-X),x3=m3^2-x2-X,y3=m3*(X-x3)-Y);
    if(x3!=u || y3!=v,error("division inverse has incorrect triple"));
    my(T=(Y+v)/(X-u),L=matrix(18,9,i,h,
      my(i0=(i-1)%9,i1=(i-1)\9,h0=(h-1)%3+1,h1=(h-1)\3);
      polcoef(lift(if(h1==2,-if(i1,T,X)*Z[h0],if(h1==i1,Z[h0],0))),i0)));
    my(U=matker(L));if(matsize(U)[2]!=1,next);
    my(H=matrix(3,3,i,h,U[3*(i-1)+h,1]));if(matdet(H)==0,next);
    my(M=H*['x,'y,1]~,Q=(M[1]-u*M[3])*M[2]^2-2*v*M[2]*M[3]^2-M[1]^2*M[3]-u*M[1]*M[3]^2-(u^2+a)*M[3]^3);
    my(F=2*'x^3+'y^3+A*'x-'y-N,c=polcoef(Q,3,'x)/2);
    if(!c || Q!=c*F,next);
    my(R=H^-1);print(["isomorphism",n,r,K,H,c]);
    for(m=-lim,lim,
      my(P=R*w77Embedded(ellmul(E,K,m),K,a));
      if(!P[3],error("unexpected rational original point at infinity"));
      my(j0=P[1]/P[3],zz=P[2]/P[3]);if(2*j0^3+zz^3+A*j0-zz!=N,error("wrong recovered point"));
      if(abs(m)<=1 || (denominator(j0)==1 && denominator(zz)==1),print(["rational",m,j0,zz]));
      if(denominator(j0)==1 && denominator(zz)==1 && (j0+r)%2 && zz%2,
        my(original=[(j0+r-1)/2,(j0-r-1)/2,(zz-1)/2]);
        if(sum(k=1,3,original[k]*(original[k]+1)*(2*original[k]+1)/6)!=n,error("wrong witness"));
        print(["WITNESS",n,r,m,original])));
    return(H));
  print(["no-projective-isomorphism",n,r,#emb]);[];
}
w77RankOneIso(n,r,effort=0,lim=15) = {
  my(S=w77AffineModel(n,r),E0=ellinit([S[3],S[4]]),v,E=ellminimalmodel(E0,&v),R=ellrank(E,effort));
  if(R[2]!=1 || #R[4]!=1,print(["not-certified-rank-one",n,r,R[1],R[2],#R[4]]);return());
  my(G=ellsaturation(E,R[4],4),K=ellchangepointinv(G[1],v));
  print(["testing-class",n,r,K]);w77FlexIso(n,r,K,lim);
}
