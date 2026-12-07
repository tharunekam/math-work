w77Jacobian(n,r)={
  my(A=6*r^2-2,N=24*n,F=2*x^3+y^3+A*x-y-N,H=6*A*x^2*y-6*x*y^2-18*N*x*y-2*x-A^2*y);
  my(E=ellminimalmodel(ellinit(ellfromeqn(F))), R=ellrank(E,0), t=elltors(E)[1], flex=List());
  if(R[2]==0 && t%3!=0,
    my(px=polresultant(F,H,y), xs=nfroots(,px));
    for(i=1,#xs, my(xx=xs[i], yy=nfroots(,gcd(subst(F,x,xx),subst(H,x,xx)))); for(j=1,#yy,listput(flex,[xx,yy[j]])));
  );
  print(["jac",n,r,E[1..5],R[1],R[2],t,Vec(flex)]);
}
