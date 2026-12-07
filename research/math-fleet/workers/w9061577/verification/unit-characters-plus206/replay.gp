w77FactoredElement(K,z)={if(type(z)=="t_MAT",return(z));Mat([z,1])}
w77PrincipalIdentity(K,fac,idl)={
 my(V=Map(),u);
 for(k=0,matsize(fac)[1],my(D=if(k,idealfactor(K,fac[k,1]),idealfactor(K,idl)),e=if(k,fac[k,2],-1));for(r=1,matsize(D)[1],my(key=Str(idealhnf(K,D[r,1])));mapput(V,key,if(mapisdefined(V,key,&u),u,0)+e*D[r,2])));
 my(mm=Mat(V));for(i=1,matsize(mm)[1],if(mm[i,2],error("incorrect factored ideal identity")));1
};
w77Evaluate(K,fact,root)={
 my(ans=root^0);for(i=1,matsize(fact)[1],my(z=fact[i,1]);if(type(z)=="t_COL",z=nfbasistoalg(K,z));z=lift(z);if(type(z)=="t_POL",z=subst(z,variable(K.pol),root));z=ans^0*z;if(z==0,error("nonunit residue factor"));ans*=z^fact[i,2]);lift(ans)
};
w77NormSign(K,T)=prod(i=1,matsize(T)[1],sign(nfeltnorm(K,T[i,1]))^(abs(T[i,2])%2));
w77UnitTable(K,F,h,normalization,idl,primeBound=1200)={
 my(Q=normalization[1],C=normalization[2],L=normalization[3],qv=variable(Q));if(K.pol!=Q||poldegree(Q)!=4||polsturm(Q)!=2,error("wrong field"));if(subst(Q,qv,L*qv)!=C*F,error("norm normalization"));if(idealnorm(K,idl)!=abs(C*h),error("ideal norm"));my(z=bnfisprincipal(K,idl,5));if(z[1]!=0*z[1],error("supply principal ideal"));my(alpha=w77FactoredElement(K,z[2]),U=bnfunits(K)[1],one=idealhnf(K,1));if(#U!=3,error("unit rank"));w77PrincipalIdentity(K,alpha,idl);for(i=1,2,w77PrincipalIdentity(K,U[i],one));print(["field",Vec(F),h,L,Q,C]);print(["signs",w77NormSign(K,U[1]),w77NormSign(K,U[2]),w77NormSign(K,alpha),sign(C*h)]);
 forprime(p=3,primeBound,if((poldisc(Q)*numerator(C)*denominator(C)*h*L)%p==0,next);my(rs=polrootsmod(Q,p),out=List());for(i=1,#rs,my(v);iferr(v=[lift(rs[i]),w77Evaluate(K,U[1],rs[i]),w77Evaluate(K,U[2],rs[i]),w77Evaluate(K,alpha,rs[i])],err,next);listput(out,v));if(#out,print(["prime",p,Vec(out)])));print(["finished",primeBound]);
};
F=-9335*x^4-232084*x^3+190896*x^2-137224*x-527636;L=9335;C=L^4/pollead(F);Q=subst(F,x,x/L)*C;K=bnfinit(Q,1);th=Mod(x,Q);J=idealhnf(K,L,th);B=ideallist(K,169,4)[169];
for(i=1,#B,idl=idealmul(K,J,B[i]);AA=matconcat([nfalgtobasis(K,L),-nfalgtobasis(K,th),-idl]);M=mathnf(matkerint(AA)[1..2,]);if(M==[13,9;0,1],print(["chosen",i,M]);w77UnitTable(K,F,169,[Q,C,L],idl,1200)));
