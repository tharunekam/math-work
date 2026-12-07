\\ Export compact units and a principal ideal generator in odd residue fields.
\\ K = bnfinit(Q,1). F is the original binary polynomial at t=1.
\\ normalization=[Q,C,L] and N(L*s-theta*t)=C*F(s,t).
w77FactoredElement(K,z)={
 if(type(z)=="t_MAT",return(z));
 Mat([z,1])
}
w77PrincipalIdentity(K,fac,I)={
 my(V=Map(),n=0,u);
 for(k=0,matsize(fac)[1],
   my(D=if(k,idealfactor(K,fac[k,1]),idealfactor(K,I)));
   my(e=if(k,fac[k,2],-1));
   for(r=1,matsize(D)[1],
     my(key=Str(idealhnf(K,D[r,1])));
     mapput(V,key,if(mapisdefined(V,key,&u),u,0)+e*D[r,2])
   )
 );
 my(mm=Mat(V));for(i=1,matsize(mm)[1],if(mm[i,2],error("incorrect factored ideal identity")));
 1
}
w77Evaluate(K,fact,root)={
 my(ans=root^0);
 for(i=1,matsize(fact)[1],
   my(z=fact[i,1]);
   if(type(z)=="t_COL",z=nfbasistoalg(K,z));
   z=lift(z);if(type(z)=="t_POL",z=subst(z,variable(K.pol),root));
   z=ans^0*z;if(z==0,error("individual factor not a residue unit"));
   ans*=z^fact[i,2]
 );
 lift(ans)
}
w77NormSign(K,T)=prod(i=1,matsize(T)[1],sign(nfeltnorm(K,T[i,1]))^(abs(T[i,2])%2));
w77UnitTable(K,F,h,normalization,I,primeBound=3000)={
 my(Q=normalization[1],C=normalization[2],L=normalization[3],qv=variable(Q));
 if(K.pol!=Q || poldegree(Q)!=4 || polsturm(Q)!=2,error("wrong field or signature"));
 if(subst(Q,qv,L*qv)!=C*F,error("norm normalization"));
 if(idealnorm(K,I)!=abs(C*h),error("ideal norm"));
 my(z=bnfisprincipal(K,I,5));
 if(z[1]!=0*z[1],error("supply a principal ideal"));
 my(alpha=w77FactoredElement(K,z[2]),U=bnfunits(K)[1],unitIdeal=idealhnf(K,1));
 if(#U!=3,error("unexpected unit rank"));
 w77PrincipalIdentity(K,alpha,I);
 for(i=1,2,w77PrincipalIdentity(K,U[i],unitIdeal));
 print(["field",Vec(F),h,L,Q,C]);
 print(["signs",w77NormSign(K,U[1]),w77NormSign(K,U[2]),w77NormSign(K,alpha),sign(C*h)]);
 forprime(p=3,primeBound,
   if((poldisc(Q)*numerator(C)*denominator(C)*h*L)%p==0,next);
   my(rs=polrootsmod(Q,p),out=List());
   for(i=1,#rs,
     my(v);iferr(v=[lift(rs[i]),w77Evaluate(K,U[1],rs[i]),w77Evaluate(K,U[2],rs[i]),w77Evaluate(K,alpha,rs[i])],err,next);
     listput(out,v)
   );
   if(#out,print(["prime",p,Vec(out)]))
 );
 print(["finished",primeBound]);
};