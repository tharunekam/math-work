\\ Compose arbitrary two-cover classes via the cubic Kummer algebra.
\\ Load fixed-thue.gp first. The cubic is required to be irreducible.
w77Class(C,a,b)={
  my(R=C[1],Xmap=C[2][1],S=subst(Xmap*'y^2,'y,1),
     th=Mod('t,'t^3+a*'t+b),H=S-th*R,A=pollead(H),W=H/A);
  if(Xmap*'y^2!=S,error("unexpected abscissa chart"));
  my(c=polcoef(W,3)/2,d=(polcoef(W,2)-c^2)/2);
  if(W!=('x^2+c*'x+d)^2 || !issquare(norm(A)),error("invalid Kummer square identity"));
  A
};

w77ConicCover(A,a,b)={
  my(th=Mod('t,'t^3+a*'t+b));
  my(M=vector(3,k,matrix(3,3,i,j,polcoef(lift(A*th^(i+j-2)),k-1,'t))));
  my(T=M[3]/content(M[3],1),z=qfsolve(T));
  if(type(z)!="t_COL" || matdet(T)==0,error("invalid descent conic"));
  my(P=qfparam(T,z),u=P*['x^2,'x,1]~,F=-(u~*M[2]*u),G=u~*M[1]*u);
  if(u~*M[3]*u!=0 || matdet(P)==0,error("incorrect conic parametrization"));
  my(V=sum(i=1,3,u[i]*th^(i-1)));
  if(A*V^2!=G-th*F,error("Kummer norm identity failed"));
  my(D=denominator([F,G],1));
  [D^2*F,[D^2*G/'y^2]]
};

w77AllCoverData(a,b)={
  if(!polisirreducible('t^3+a*'t+b),error("this audit assumes cubic field"));
  my(C=ell2cover(ellinit([a,b])),B=vector(#C,i,w77Class(C[i],a,b)),out=List());
  for(m=1,2^#C-1,
    my(I=select(i->bittest(m,i-1),[1..#C]));
    if(#I==1,listput(out,C[I[1]]),
      my(A=prod(i=1,#I,B[I[i]]),Q=w77ConicCover(A,a,b));
      listput(out,Q)
    )
  );
  Vec(out)
};
