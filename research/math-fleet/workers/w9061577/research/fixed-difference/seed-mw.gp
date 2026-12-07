\\ Read search/fibers.gp and research/fixed-difference/seed-points.gp first.
w77JSONPoint(P) = if(#P==1,[],vector(2,i,[Str(numerator(P[i])),Str(denominator(P[i]))]));
w77SeedMWData(n,r,j,z,effort=0) = {
  my(S=w77SeedChart(n,r,j,z),A=6*r^2-2,N=24*n,E0=ellinit([6*A,-2*A^3-27*N^2+4]),v,E=ellminimalmodel(E0,&v));
  my(K=ellchangepoint(S[11],v),R=ellrank(E,effort,[K]),G=R[4],full=(#G==R[2]),c2=elllocalred(E,2)[4]);
  my(F=factor(30*c2),bound=F[matsize(F)[1],1]+1);
  if(!#G,G=[K];full=0);
  if(full,G=ellsaturation(E,G,bound));
  my(T=w77Torsion(E));
  print(["mw-data",n,r,R[1],R[2],c2,bound,full,vector(#G,i,w77JSONPoint(ellchangepointinv(G[i],v))),vector(#T,i,w77JSONPoint(ellchangepointinv(T[i],v)))]);
}
