\\ Enumerate the only possible principal ideals of a primitive binary form.
\\ This function computes integral ideals only. Principality is tested externally.
\\ Supply K and [Q,C,L] from the same normalized quartic Thue structure.

w77PrimeNormParts(K,pr,i,e)={
  if(i>#pr,return(if(e==0,[idealhnf(K,1)],[])));
  my(output=List(),f=pr[i].f);
  for(k=0,e\f,
    my(a=idealpow(K,pr[i],k),rest=w77PrimeNormParts(K,pr,i+1,e-k*f));
    for(j=1,#rest,listput(output,idealmul(K,a,rest[j])))
  );
  Vec(output)
}

w77PrimitiveBinaryIdeals(K,normalization,h)={
  my(Q=normalization[1],C=normalization[2],L=normalization[3]);
  if(h==0 || K.pol!=Q,error("invalid field normalization"));
  my(theta=Mod(variable(Q),Q));
  my(J=idealadd(K,idealhnf(K,L),idealhnf(K,theta)));
  if(idealnorm(K,J)!=abs(C),error("failed primitive content bound"));
  my(candidates=[J],fa=factor(abs(h)));
  for(i=1,matsize(fa)[1],
    my(pr=idealprimedec(K,fa[i,1]),parts=w77PrimeNormParts(K,pr,1,fa[i,2]),nexts=List());
    for(j=1,#candidates,for(k=1,#parts,listput(nexts,idealmul(K,candidates[j],parts[k]))));
    candidates=Vec(nexts)
  );
  for(i=1,#candidates,if(idealnorm(K,candidates[i])!=abs(C*h),error("bad norm")));
  candidates
}
