w77Sum9Ideal()={
 my(F=145*x^4-592*x^3+1356*x^2+2912*x-4028,h=4,T=thueinit(F,0),Q=T[1][1],L=T[1][3],C=T[1][2],K=bnfinit(Q,1),theta=Mod(variable(Q),Q),J=idealadd(K,idealhnf(K,L),idealhnf(K,theta)),ls=w77IdealsOfNorm(K,h),U=K.fu);
 if(poldegree(Q)!=4 || polsturm(Q)!=2 || #U!=2 || idealnorm(K,J)!=abs(C),error("signature or content"));for(i=1,#U,if(abs(nfeltnorm(K,U[i]))!=1 || idealhnf(K,U[i])!=idealhnf(K,1),error("bad unit")));
 print(["field9",Q,C,L,#ls,K.cyc]);for(i=1,#ls,my(id=idealmul(K,J,ls[i]),power=idealpow(K,id,2),pair=bnfisprincipal(K,power,5),ff=pair[2],bad=w77CompactIdentity(K,ff,power),tau=w77CompactResidue(K,ff,2));if(idealnorm(K,id)!=abs(C*h),error("norm"));my(cert=w77Independence(K,C*h*bad,concat(concat([-1],U),[tau]),2));print(["content-ideal-nonprincipal",i,cert]));
 print(["excluded",9,3,4,#ls])
}
