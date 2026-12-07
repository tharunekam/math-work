\\ Load after the ordinary W77 unit/ideal routines, before invoking w77CertUnit.
\\ Reduce a product of elements at a simple degree-one p-adic place even when
\\ individual factors have cancelling nonzero positive or negative valuations.
w77Evaluate(K,fact,root)={
  my(p=root.mod,Q=K.pol,v=variable(Q),D=deriv(Q),rw=lift(root),m=p);
  if(subst(Q,v,rw)%p || subst(D,v,rw)%p==0,error("not a simple degree-one root"));
  my(rows=vector(matsize(fact)[1]));
  for(i=1,#rows,
    my(z=fact[i,1]);
    if(type(z)=="t_COL",z=nfbasistoalg(K,z));
    z=lift(z);
    my(d=denominator(z,1));
    rows[i]=[d*z,d,fact[i,2]]
  );
  for(iter=0,9,
    my(ans=Mod(1,p),ord=0,ready=1);
    for(i=1,#rows,
      my(row=rows[i],u=lift(Mod(subst(row[1],v,rw),m)));
      if(!u,ready=0;break);
      my(du=valuation(u,p),dv=valuation(row[2],p));
      ord+=row[3]*(du-dv);
      ans*= (Mod(u/p^du,p)/Mod(row[2]/p^dv,p))^row[3]
    );
    if(ready,
      if(ord,error("factored element is not a unit at this place"));
      return(lift(ans))
    );
    m*=m;
    rw=lift(Mod(rw,m)-Mod(subst(Q,v,rw),m)/Mod(subst(D,v,rw),m));
    if(subst(Q,v,rw)%m,error("Hensel root invariant failed"))
  );
  error("unresolved factor valuation after 512 p-adic digits")
};

w77EvaluateControl()={
  my(K=bnfinit(x^2-2,1),r=Mod(3,7));
  if(w77Evaluate(K,[7,1;x-3,-1],r)!=1,error("7/(theta-3) mismatch"));
  if(w77Evaluate(K,[x+4,1;x-3,-1],r)!=2,error("cancelled linear factors mismatch"));
  if(w77Evaluate(K,Mat([(x-3)/7,1]),r)!=1,error("rational denominator mismatch"));
  if(w77Evaluate(K,[x+4,3;x-3,-3],r)!=1,error("signed exponent mismatch"));
  my(rejected=0);iferr(w77Evaluate(K,[7,1;x-3,-1],Mod(4,7)),err,rejected=1);
  if(!rejected,error("nonunit accepted"));
  print(["w77EvaluateControl","pass",4,1])
};
