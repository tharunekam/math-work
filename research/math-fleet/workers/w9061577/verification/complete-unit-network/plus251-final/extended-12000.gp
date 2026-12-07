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

w77CertUnit(F)={
 my(L=abs(pollead(F)),C=L^4/pollead(F),Q=C*subst(F,x,x/L),K=bnfinit(Q,1),J=idealhnf(K,L,Mod(x,Q)));if(polsturm(Q)!=2||!polisirreducible(Q)||idealnorm(K,J)!=abs(C),error("field/ideal prerequisite"));
 my(idl=J,v=bnfisprincipal(K,idl,0),e=1);for(i=1,#v,e=lcm(e,K.cyc[i]/gcd(K.cyc[i],v[i])));if(e==1,print(["principal-candidate"]);w77UnitTable(K,F,1,[Q,C,L],J,12000);return(1));my(ell=factor(e)[1,1],power=idealpow(K,idl,e),tau=w77FactoredElement(K,bnfisprincipal(K,power,5)[2]),units=bnfunits(K)[1],one=idealhnf(K,1));w77PrincipalIdentity(K,tau,power);for(j=1,2,w77PrincipalIdentity(K,units[j],one));print(["field-and-ideal",F,1,Q,C,L,e,ell,v,K.cyc,idl]);my(rows=List(),receipt=List(),need=if(ell==2,4,3));
 forprime(p=3,3000,if((p-1)%ell||((poldisc(Q)*C*L*9)%p)==0,next);my(roots=polrootsmod(Q,p),pg=znprimroot(p));for(i=1,#roots,my(z=roots[i],vv);iferr(vv=[w77Evaluate(K,units[1],z),w77Evaluate(K,units[2],z),w77Evaluate(K,tau,z)],E,next);if(ell==2,vv=concat([-1],vv));my(row=vector(need,k,lift(znlog(Mod(vv[k],p),pg))%ell),mm=matrix(#rows+1,need,i,j,if(i<=#rows,rows[i][j],row[j])));if(matrank(Mod(mm,ell))>#rows,listput(rows,row);listput(receipt,[p,lift(z),row]));if(#rows==need,print(["certified-nonprincipal",e,ell,Vec(receipt)]);return(1))));error("inconclusive");
};
w77CertUnit(Pol([-49583, -671136, 1577340, -3590784, -7969500]));
