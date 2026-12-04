\\ Construct the eight genuinely new 2-descent classes by translating one
\\ explicit PARI Selmer quartic by the three independent old points.
runclass(fam,d,P,k,mask)={
  my(E=ellinit([0,0,0,0,-432*d^2]),q=t^3-4*d,tt=Mod(t,q),basis=[1,tt,tt^2]);
  my(A=subst(subst(C[k][2][1],x,0),y,1),B=subst(C[k][1],x,0),alpha=A-3*B*tt^2);
  my(S=[0]);for(i=1,3,if(bittest(mask,i-1),S=elladd(E,S,P[i])));
  if(S!=[0],alpha*=denominator(S[1])*(S[1]-3*tt^2));
  my(cont=abs(content(lift(alpha))),fac=factor(cont));for(i=1,matsize(fac)[1],alpha/=fac[i,1]^(2*(fac[i,2]\2)));
  my(G=vector(3,e,matrix(3,3,i,j,polcoef(lift(alpha*basis[i]*basis[j]),e-1,t))));
  my(sol=qfsolve(G[2]));if(type(sol)!="t_COL",error("missing conic point ",[mask,sol]));
  my(V=qfparam(G[2],sol)*[x^2,x,1]~);
  if(V~*G[2]*V!=0,error("bad conic parametrization"));
  my(H=-3*(V~*G[3]*V),cf=abs(content(H)),fa=factor(cf),scale=prod(i=1,matsize(fa)[1],fa[i,1]^(fa[i,2]\2)));
  H/=scale^2;
  my(m,n,T1=hyperellminimalmodel(H,&m),T2=hyperellred(T1,&n),M=m[2]*n[2]);
  if(hyperellchangecurve(H,m)!=T1||hyperellchangecurve(T1,n)!=T2,error("model change"));
  print("fiber ",fam," new mask ",mask," minimal model ",T2);
  my(h=400000,rat=hyperellratpoints(T2,h,1));
  if(!#rat,print("no point ",fam," ",mask," height ",h);return());
  my(a=rat[1][1],zs=M*[a,1]~,v=subst(V,x,zs[1]/zs[2]),xx=-3*(v~*G[1]*v)/(v~*G[3]*v),yy);
  if(!issquare(xx^3-432*d*d,&yy),error("failed lift ",[fam,mask,rat,a,zs]));
  my(b=-432*d^2,T=[(xx+4*b/xx^2)/9, yy*(1-8*b/xx^3)/27]);print("INDEPENDENT FOURTH ",fam," mask ",mask," parameter ",rat," dual ",[xx,yy]," weighted ",T);
};
