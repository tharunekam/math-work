w77PlaneCandidates(F,h,tag)={
 my(T=thueinit(F,0),K=T[2],Q=T[1][1],C=T[1][2],L=T[1][3],theta=Mod(variable(Q),Q),J=idealadd(K,idealhnf(K,L),idealhnf(K,theta)),ls=w77IdealsOfNorm(K,h));
 if(idealnorm(K,J)!=abs(C),error("content ideal norm"));print(["field",tag,h,T[1],#ls]);
 for(i=1,#ls,my(id=idealmul(K,J,ls[i]),B=matconcat([nfalgtobasis(K,L),-nfalgtobasis(K,theta),-idealhnf(K,id)]),W=matkerint(B),M=mathnf(W[1..2,]));if(idealnorm(K,id)!=abs(C*h),error("wrong norm"));print(["lattice",tag,h,i,bnfisprincipal(K,id,0),M]))
}
