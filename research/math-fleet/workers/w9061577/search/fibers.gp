\\ Load with read("search/fibers.gp") in PARI/GP.
\\ witness() checks all integrality, parity, and the original integer polynomial.
w77P(a) = a*(a+1)*(2*a+1)/6;
w77Witness(n,j,d,h,Q,v) = {
  if(#Q==1,return([]));
  my(T=ellchangepointinv(Q,v), z=-T[1]/d, r=T[2]/(d^2*h));
  if(denominator(z)!=1 || denominator(r)!=1,return([]));
  if(z%2!=1 || (j+r)%2!=1,return([]));
  my(a=(j+r-1)/2, b=(j-r-1)/2, c=(z-1)/2);
  if(w77P(a)+w77P(b)+w77P(c)!=n,error("inverse map failed"));
  vecsort([a,b,c]);
}
w77Torsion(E) = {
  my(T=elltors(E),L=[[0]]);
  for(i=1,#T[2],
    my(old=L,G=T[3][i],m=T[2][i]);
    L=concat(vector(m,k,apply(P->elladd(E,P,ellmul(E,G,k-1)),old))));
  if(#L!=T[1],error("torsion enumeration failed"));
  L;
}
w77Walk(E,n,j,d,h,v,G,i,budget,Q,L,W) = {
  if(i>#G,
    for(k=1,#L,my(t=w77Witness(n,j,d,h,elladd(E,Q,L[k]),v));if(#t,listput(W,t)));
    return());
  for(a=-budget,budget,
    w77Walk(E,n,j,d,h,v,G,i+1,budget-abs(a),elladd(E,Q,ellmul(E,G[i],a)),L,W));
}
w77Fiber(n,j,effort=0,budget=3,height=2000) = {
  if(j==0,error("nonzero j required"));
  my(M=24*abs(j), A=24*n-2*j*(j^2-1), wanted=if(j%2,0,6*j), localok=0);
  forstep(z=1,M-1,2,if((A-z^3+z-wanted)%M==0,localok=1;break));
  if(!localok,print(["local",n,j]);return());
  my(d=core(6*j),h=sqrtint(6*j/d),v);
  if(d*h^2!=6*j,error("squarefree decomposition"));
  my(E=ellminimalmodel(ellinit([-d^2,d^3*A]),&v),L=w77Torsion(E),W=List());
  my(short=if(height>0,ellratpoints(E,height),[]));
  for(i=1,#short,my(t=w77Witness(n,j,d,h,short[i],v));if(#t,listput(W,t)));
  my(R=ellrank(E,effort),G=R[4]);
  w77Walk(E,n,j,d,h,v,G,1,budget,[0],L,W);
  print(["descent",n,j,E[1..5],[R[1],R[2]],#G,#L,#short,Set(Vec(W))]);
}
w77Range(n,lo,hi,effort=0,budget=3,height=2000) = {
  for(j=lo,hi,if(j!=0,w77Fiber(n,j,effort,budget,height)));
}
