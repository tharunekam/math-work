\\ The seed j,z is in the original rational C_r affine chart.
w77SeedChart(n,r,j,z) = {
  my(A=6*r^2-2,N=24*n);
  if(2*j^3+z^3+A*j-z!=N,error("wrong fixed-difference seed"));
  my(iv=3*z^2-1,t=-(6*j^2+A)/iv,q=6*j+3*z*t^2);
  if(!q,error("chosen seed is itself a flex"));
  my(h=6*z*t,h2=3*z,a=h2^2-4*iv,b=2*h*h2-12*t*iv);
  my(c=h^2+2*q*h2-12*t^2*iv,d=2*q*h-4*(t^3+2)*iv);
  my(B=d*b-4*q^2*a,C=q^2*b^2+a*d^2-4*q^2*a*c);
  my(X=d^2/(4*q^2)-c,Y=(-d*X-2*q^2*b)/(2*q),K=[(X+c/3)/4,Y/8]);
  my(E=ellinit([6*A,-2*A^3-27*N^2+4]));
  if(B-c^2/3!=16*E.a4 || C-B*c/3+2*c^3/27!=64*E.a6 || !ellisoncurve(E,K),error("inconsistent seed chart"));
  [n,r,j,z,t,q,a,b,c,d,K];
}
w77SeedInverse(S,P) = {
  my(j=S[3],z=S[4],t0=S[5],q=S[6],a=S[7],b=S[8],c=S[9],d=S[10]);
  if(#P==1,return([j,z]));
  my(X=4*P[1]-c/3,W=8*P[2],A=X^2-4*q^2*a);
  if(!A,error("inverse chart at infinity"));
  my(u=(2*q*W+d*X+2*q^2*b)/A,t=t0+u,Y=(X*u^2-d*u)/(2*q)-q);
  my(h=(Y-6*j-3*z*t^2)/(2*(2+t^3)),J=j+h,Z=z+t*h);
  if(2*J^3+Z^3+(6*S[2]^2-2)*J-Z!=24*S[1],error("bad inverse point"));
  [J,Z];
}
w77SeedSearch(n,r,j,z,effort=0,lim=7) = {
  my(S=w77SeedChart(n,r,j,z),A=6*r^2-2,N=24*n,E0=ellinit([6*A,-2*A^3-27*N^2+4]),v,E=ellminimalmodel(E0,&v));
  if(S[7]>=0,error("this exact search expects negative quartic leading coefficient"));
  my(K=ellchangepoint(S[11],v));
  if(ellorder(E,K),error("non-torsion known point required"));
  my(R=ellrank(E,effort,[K]),G=R[4],full=(#G==R[2]));
  if(!#G,G=[K];full=0);
  if(full,G=ellsaturation(E,G,4));
  my(tors=w77Torsion(E),npts=0,integral=List(),wins=List());
  print(["seed-generators",n,r,R[1],R[2],G,#tors,lim]);
  my(mults=vector(#G,i,vector(2*lim+1,k,ellmul(E,G[i],k-1-lim))));
  forvec(c=vector(#G,i,[-lim,lim]),
    if(sum(i=1,#G,abs(c[i]))>lim,next);
    my(Q=[0]);for(i=1,#G,Q=elladd(E,Q,mults[i][c[i]+lim+1]));
    for(i=1,#tors,my(P=ellchangepointinv(elladd(E,Q,tors[i]),v),V=w77SeedInverse(S,P),J=V[1],Z=V[2]);npts++;
      if(denominator(J)==1 && denominator(Z)==1,listput(integral,[c,i,J,Z]);
        if((J+r)%2 && Z%2,my(O=[(J+r-1)/2,(J-r-1)/2,(Z-1)/2]);
          if(sum(k=1,3,O[k]*(O[k]+1)*(2*O[k]+1)/6)!=n,error("bad witness"));
          listput(wins,O);print(["WITNESS",n,r,O])))));
  print(["seed-search",n,r,npts,Vec(integral),Vec(wins)]);
}
