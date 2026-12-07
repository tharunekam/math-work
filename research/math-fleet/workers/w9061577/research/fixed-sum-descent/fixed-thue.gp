\\ PARI/GP 2.15.4. A normalized integral model Y²=X³+aX+b is assumed.
w77Neutral(a,b)={
  my(f='x^3+a*'x+b, D=abs(poldisc(f)), E=ellinit([a,b]), out=List());
  if(!D,error("singular model"));
  fordiv(D,yq,
    my(roots=nfroots(,f-yq^2));
    for(i=1,#roots,
      my(xq=roots[i]);
      if(denominator(xq)==1 && (3*xq^2+a)%(2*yq)==0,
        my(P=ellmul(E,[xq,yq],2));
        if(#P==2 && denominator(P,1)==1,listput(out,P[1]))
      )
    )
  );
  Set(Vec(out))
};

w77Reverse4(F)=sum(k=0,4,polcoef(F,k)*'x^(4-k));
w77At4(F,s,t)=sum(k=0,4,polcoef(F,k)*s^k*t^(4-k));
w77BezBound(F,G)={
  my(u=gcdext(F,G));
  if(poldegree(u[3])>0,error("cover covariants share a zero"));
  denominator([u[1]/u[3],u[2]/u[3]],1)
};

w77QuarticData(C)={
  my(R=C[1], q=content(R,1), scale2=q/core(q), F=R/scale2,
     p=C[2][1], S=subst(p*'y^2,'y,1), L=denominator(S,1), G=L*S, B=L*scale2);
  if(poldegree(F)!=4 || denominator(F,1)!=1,error("expected an integral quartic"));
  if(p*'y^2!=S,error("unexpected quartic abscissa formula"));
  my(D=lcm(w77BezBound(F,G),w77BezBound(w77Reverse4(F),w77Reverse4(G))));
  my(W=sqrtint(D/core(D)));
  [F,G,B,D,divisors(W)]
};

w77LocalRhs(F,G,B,j,mods)={
  my(mask=vector(#mods));
  for(i=1,#mods,
    my(m=mods[i], row=vector(m), s0=gcd(12*j,m));
    for(s=0,m-1,for(t=0,m-1,
      if(gcd(gcd(s,t),m)==1,
        my(q=w77At4(F,s,t), h=w77At4(G,s,t));
        if(!j || (h+6*j*B*q)%s0==0,row[q%m+1]=1)
      )
    ));
    mask[i]=row
  );
  mask
};

w77Cover(C,j=0,solve=0)={
  my(data=w77QuarticData(C), F=data[1],G=data[2],B=data[3],D=data[4], V=data[5]);
  my(mods=[16,9,5,7,11,13,17,19,23,29,31], M=w77LocalRhs(F,G,B,j,mods), rhs=List());
  for(i=1,#V,my(h=V[i]^2,ok=1);
    for(k=1,#mods,if(!M[k][h%mods[k]+1],ok=0;break));
    if(ok,listput(rhs,h))
  );
  print(["quartic-input",F,B,factor(D),#V,#rhs,Vec(rhs)]);
  if(!solve || !#rhs,return([]));
  my(T=thueinit(F,1),pts=List());
  for(i=1,#rhs,
    my(answers=thue(T,rhs[i]));
    for(k=1,#answers,
      my(s=answers[k][1],t=answers[k][2]);
      if(gcd(s,t)==1,
        if(w77At4(F,s,t)!=rhs[i],error("incorrect Thue orientation"));
        my(X=w77At4(G,s,t)/(B*rhs[i]));
        if(denominator(X)==1,listput(pts,X))
      )
    )
  );
  Set(Vec(pts))
};

w77Source(n,j,X)={
  if(!j || X%(6*j)!=0,return([]));
  my(z=-X/(6*j),q=(24*n-2*j^3+2*j-z^3+z)/(6*j),d);
  if(z%2!=1 || denominator(q)!=1 || q<0 || !issquare(q,&d),return([]));
  if((d+j)%2!=1,return([]));
  [(j+d-1)/2,(j-d-1)/2,(z-1)/2]
};

w77FixedThue(n,j,solve=0)={
  my(a=-36*j^2,b=216*j^3*(24*n-2*j^3+2*j), E=ellinit([a,b]), C=ell2cover(E));
  my(z=w77Neutral(a,b),taken=List(),res=List());
  print(["neutral-integral-X",n,j,z]);
  for(i=1,#z,my(w=w77Source(n,j,z[i]));if(#w,listput(res,w)));
  for(i=1,#C,
    my(q=w77Cover(C[i],j,solve));listput(taken,q);
    for(k=1,#q,my(w=w77Source(n,j,q[k]));if(#w,listput(res,w)))
  );
  [n,j,#C,#C==0 || (solve && #C==1),Vec(taken),Vec(res)]
};

\\ Construct the exact cover for a rational representative Q=(u/D²,v/D³)
\\ in a possibly missing sum of two-Selmer basis classes.
w77PointCover(a,b,Q)={
  my(D=sqrtint(denominator(Q[1])),u=Q[1]*D^2,v=Q[2]*D^3,T='x);
  if(denominator([u,v],1)!=1 || v^2!=u^3+a*u*D^4+b*D^6,error("invalid square denominator or point"));
  my(F=T^4-6*u*T^2+8*v*T-3*u^2-4*a*D^4);
  my(G=u*T^4-4*v*T^3+(6*u^2+4*a*D^4)*T^2-4*u*v*T+u^3+4*b*D^6);
  [F,[G/(D^2*'y^2)]]
};
