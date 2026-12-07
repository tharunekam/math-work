w77Group43(F,h)={
 my(T=thueinit(F,0),K=bnfinit(T[1][1],1),a=h*T[1][2],U=K.fu,one=idealhnf(K,1));
 if(K.pol!=T[1][1] || K.cyc!=[4,2,2] || polsturm(K.pol)!=2 || poldegree(K.pol)!=4 || #U!=2,error("unexpected field"));
 for(i=1,#U,if(abs(nfeltnorm(K,U[i]))!=1 || idealhnf(K,U[i])!=one,error("bad unit")));
 my(classes=K.cyc,gens=K.gen,bad=abs(a),elts=concat([-1],U));
 for(i=1,#classes,my(id=idealpow(K,gens[i],classes[i]),ff=bnfisprincipal(K,id,5)[2]);bad=lcm(bad,w77CompactIdentity(K,ff,id));elts=concat(elts,[w77CompactResidue(K,ff,2)]));
 print(["class-injection",2,w77Independence(K,bad,elts,2)]);
 my(fa=factor(abs(a)),all=[one],coordinates=[vector(#classes)~]);
 for(i=1,matsize(fa)[1],my(pr=idealprimedec(K,fa[i,1]),parts=w77IdealSlices(K,pr,1,fa[i,2]),ni=List(),nc=List());for(j=1,#parts,my(pair=bnfisprincipal(K,parts[j],5),v=pair[1],principal=parts[j]);for(k=1,#v,principal=idealmul(K,principal,idealpow(K,gens[k],-v[k])));w77CompactIdentity(K,pair[2],principal);for(k=1,#all,listput(ni,idealmul(K,all[k],parts[j]));listput(nc,coordinates[k]+v)));all=Vec(ni);coordinates=Vec(nc);print(["certified-parts",fa[i,1],#parts,#all]));
 my(remaining=List());for(i=1,#all,if(idealnorm(K,all[i])!=abs(a),error("incorrect norm"));if(sum(j=1,#classes,coordinates[i][j]%classes[j])==0,listput(remaining,i)));print(["classified-ideals",#all,Vec(remaining)]);
 my(Q=T[1][1],L=T[1][3]);for(k=1,#remaining,my(i=remaining[k],id=all[i],B=matconcat([nfalgtobasis(K,L),-nfalgtobasis(K,Mod(variable(Q),Q)),-idealhnf(K,id)]),W=matkerint(B),M=mathnf(W[1..2,]));print(["binary-lattice",i,M]));Vec(remaining)
}
