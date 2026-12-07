w77Content(F,h)={
 my(T=thueinit(F,0),K=T[2],Q=T[1][1],C=T[1][2],L=T[1][3],J=idealadd(K,idealhnf(K,L),idealhnf(K,Mod(variable(Q),Q))),v=w77IdealsOfNorm(K,h));
 if(idealnorm(K,J)!=abs(C),error("content norm mismatch"));print(["content-ideals",F,h,abs(C),#v,vector(#v,i,bnfisprincipal(K,idealmul(K,J,v[i]),0))])
}
