w77CompactIdentity(K,ff,id)={
 my(n=matsize(ff)[1],fac=vector(n,j,idealfactor(K,ff[j,1])),target=idealfactor(K,id),bad=1);
 for(j=0,n,my(current=if(j==0,target,fac[j]));for(i=1,matsize(current)[1],my(pr=current[i,1],v=sum(k=1,n,ff[k,2]*idealval(K,ff[k,1],pr)));if(v!=idealval(K,id,pr),error("factored identity"));bad=lcm(bad,pr.p)));
 bad
}
w77CompactResidue(K,ff,p)=nffactorback(K,ff[,1],vector(matsize(ff)[1],i,ff[i,2]%p));

w77CertifiedFactored(F,h)={
 my(T=thueinit(F,0),K=bnfinit(T[1][1],1),a=h*T[1][2],ideals=w77IdealsOfNorm(K,a));
 if(K.pol!=T[1][1] || polsturm(K.pol)!=2 || poldegree(K.pol)!=4,error("field"));my(U=K.fu);if(#U!=2,error("units"));
 for(i=1,#U,if(abs(nfeltnorm(K,U[i]))!=1 || idealhnf(K,U[i])!=idealhnf(K,1),error("bad unit")));
 my(sr=w77Independence(K,a,concat([-1],U),2),neg=select(u->nfeltnorm(K,u)==-1,U),ne=List());
 print(["field",F,h,T[1],K.no,K.cyc,T[7][7],#ideals,sr]);
 for(i=1,#ideals,my(id=ideals[i],v=bnfisprincipal(K,id,0),e=1);for(k=1,#v,e=lcm(e,K.cyc[k]/gcd(K.cyc[k],v[k])));my(power=idealpow(K,id,e),pair=bnfisprincipal(K,power,5),ff=pair[2],bad=w77CompactIdentity(K,ff,power));if(e==1,my(tau=nffactorback(K,ff));if(idealhnf(K,tau)!=power,error("principal identity"));if(nfeltnorm(K,tau)!=a,if(#neg,tau=nfeltmul(K,tau,neg[1]),print(["wrong-sign",i]);next));if(nfeltnorm(K,tau)!=a || idealhnf(K,tau)!=id,error("wrong generator"));listput(ne,lift(nfbasistoalg(K,tau)));print(["principal",i]),my(ell=factor(e)[1,1],basis=if(ell==2,concat([-1],U),U),tau=w77CompactResidue(K,ff,ell));my(cert=w77Independence(K,a*bad,concat(basis,[tau]),ell));print(["nonprincipal",i,e,ell,bad,cert])));
 print(["certified-norm-representatives",#ne,#ideals]);my(out=thue(T,h,Vec(ne)));print(["verified-thue",h,out]);out
}
