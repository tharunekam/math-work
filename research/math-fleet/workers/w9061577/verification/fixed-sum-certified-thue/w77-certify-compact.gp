w77IdealSlices(K,pr,i,v)={
 if(i>#pr,return(if(v==0,[idealhnf(K,1)],[])));
 my(out=List(),f=pr[i].f);
 for(k=0,v\f,my(ipow=idealpow(K,pr[i],k),tail=w77IdealSlices(K,pr,i+1,v-k*f));for(u=1,#tail,listput(out,idealmul(K,ipow,tail[u]))));
 Vec(out)
}
w77IdealsOfNorm(K,m)={
 my(fa=factor(abs(m)),all=[idealhnf(K,1)]);
 for(i=1,matsize(fa)[1],my(localpart=w77IdealSlices(K,idealprimedec(K,fa[i,1]),1,fa[i,2]),newall=List());for(a=1,#all,for(b=1,#localpart,listput(newall,idealmul(K,all[a],localpart[b]))));all=Vec(newall));
 for(i=1,#all,if(idealnorm(K,all[i])!=abs(m),error("incorrect ideal norm")));all
}
w77Independence(K,m,elts,ell,B=3000)={
 my(rows=List(),receipt=List());
 forprime(q=3,B,if((q-1)%ell==0 && m%q!=0,my(pr=idealprimedec(K,q));for(h=1,#pr,if(pr[h].f==1,my(bid=idealstar(K,pr[h],1));if(#bid.cyc!=1 || bid.cyc[1]!=(q-1),error("bad residue group"));my(row=vector(#elts,j,lift(ideallog(K,elts[j],bid)[1])%ell));my(mm=matrix(#rows+1,#elts,i,j,if(i<=#rows,rows[i][j],row[j])));if(matrank(Mod(mm,ell))>#rows,listput(rows,row);listput(receipt,[q,h,row]));if(#rows==#elts,return(Vec(receipt)))))));
 error("inconclusive residue symbols",ell)
}
w77CertifiedThue(F,h)={
 my(T=thueinit(F,0),K=bnfinit(T[1][1],1),a=h*T[1][2],ideals=w77IdealsOfNorm(K,a));
 if(K.pol!=T[1][1],error("field mismatch"));if(polsturm(K.pol)!=2 || poldegree(K.pol)!=4,error("requires signature (2,1)"));my(U=K.fu);if(#U!=2,error("requires two known units"));
 for(i=1,#U,if(abs(nfeltnorm(K,U[i]))!=1 || idealhnf(K,U[i])!=idealhnf(K,1),error("invalid unit")));
 my(signrank=w77Independence(K,a,concat([-1],U),2));my(neg=select(u->nfeltnorm(K,u)==-1,U),ne=List());
 print(["field",F,h,T[1],K.no,K.cyc,T[7][7],#ideals,signrank]);
 for(i=1,#ideals,my(id=ideals[i],v=bnfisprincipal(K,id,0),e=1);for(k=1,#v,e=lcm(e,K.cyc[k]/gcd(K.cyc[k],v[k])));my(power=idealpow(K,id,e),tau=nffactorback(K,bnfisprincipal(K,power,5)[2]));if(idealhnf(K,tau)!=power,error("uncertified e-th principal power"));if(e==1,if(nfeltnorm(K,tau)!=a,if(#neg,tau=nfeltmul(K,tau,neg[1]),print(["wrong-sign",i]);next));if(nfeltnorm(K,tau)!=a || idealhnf(K,tau)!=id,error("wrong generator"));listput(ne,lift(nfbasistoalg(K,tau)));print(["principal",i]),my(ell=factor(e)[1,1],basis=if(ell==2,concat([-1],U),U));my(cert=w77Independence(K,a,concat(basis,[tau]),ell));print(["nonprincipal",i,e,ell,cert])));
 print(["certified-norm-representatives",#ne,#ideals]);my(out=thue(T,h,Vec(ne)));print(["verified-thue",h,out]);out
}
