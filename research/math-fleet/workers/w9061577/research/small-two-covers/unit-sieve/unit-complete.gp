\\ Run after unit-export.gp. Uses only exact integer/rational arithmetic.
w77HenselInteger(Q,p,r,k)={
 my(v=variable(Q),t=lift(r),m=p);
 my(inv=1/Mod(subst(deriv(Q,v),v,t),p));
 for(j=2,k,
   my(y=subst(Q,v,t));
   if(y%m,error("invalid lift start"));
   t+=m*lift(-Mod(y\m,p)*inv);m*=p
 );
 if(subst(Q,v,t)%m,error("invalid lifted root"));
 t
}
w77AtLift(K,fac,p,t,k)={
 my(total=0,ans=Mod(1,p),v=variable(K.pol));
 for(i=1,matsize(fac)[1],
   my(z=fac[i,1],e=fac[i,2],den=1,w);
   if(type(z)=="t_COL",z=nfbasistoalg(K,z));
   z=lift(z);
   if(type(z)=="t_POL",
      my(coeffs=Vec(z));
      for(j=1,#coeffs,den=lcm(den,denominator(coeffs[j])));
      w=subst(den*z,v,t),
      den=denominator(z);w=numerator(z)
   );
   if(type(w)!="t_INT"||type(den)!="t_INT",error("nonrational coefficient"));
   if(!w || valuation(w,p)>=k,return([]));
   my(a=valuation(w,p),b=valuation(den,p));
   total+=e*(a-b);
   ans*=(Mod(w/p^a,p)/Mod(den/p^b,p))^(e%(p-1))
 );
 if(total,error("nonzero total valuation of prescribed unit"));
 [lift(ans)]
}
w77FullComponent(K,fac,p,r)={
 for(i=0,6,
   my(k=4*2^i,t=w77HenselInteger(K.pol,p,r,k),a=w77AtLift(K,fac,p,t,k));
   if(#a,return(a[1]))
 );
 error("precision cap reached while resolving a compact factor")
}
w77CompleteUnit(F,primes)={
 my(v=variable(F),L=abs(pollead(F)),C=L^4/pollead(F),Q=C*subst(F,v,v/L));
 if(!polisirreducible(Q)||polsturm(Q)!=2,error("wrong quartic field"));
 my(K=bnfinit(Q,1),J=idealhnf(K,L,Mod(v,Q)),one=idealhnf(K,1));
 if(idealnorm(K,J)!=abs(C),error("wrong binary ideal norm"));
 my(z=bnfisprincipal(K,J,5),units=bnfunits(K)[1]);
 if(z[1]!=0*z[1]||#units!=3,error("expected principal binary ideal and unit rank two"));
 my(alpha=w77FactoredElement(K,z[2]));
 w77PrincipalIdentity(K,alpha,J);
 for(i=1,2,w77PrincipalIdentity(K,units[i],one));
 print(["field",Vec(F),1,L,Q,C]);
 print(["signs",w77NormSign(K,units[1]),w77NormSign(K,units[2]),w77NormSign(K,alpha),sign(C)]);
 for(i=1,#primes,
   my(p=primes[i],out=List());
   if(!isprime(p),error("invalid residue prime"));
   if((poldisc(Q)*C*L)%p==0,next);
   my(roots=polrootsmod(Q,p));
   for(j=1,#roots,
     my(r=roots[j],a=w77FullComponent(K,units[1],p,r),b=w77FullComponent(K,units[2],p,r),c=w77FullComponent(K,alpha,p,r));
     listput(out,[lift(r),a,b,c])
   );
   if(#out,print(["prime",p,Vec(out)]))
 );
 print(["finished",vecmax(primes)]);
}
