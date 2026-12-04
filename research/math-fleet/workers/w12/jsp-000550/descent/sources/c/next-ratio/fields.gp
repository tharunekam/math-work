default(realprecision,80);
mvNext(v)=sum(i=1,#v,2^(i-1)*v[i]);
fieldNext(a,b)={
 anext=a;bnext=b;
 my(d=9*a^2*x^6+16*a*b*x^5-50*a*b*x^3+16*a*b*x+9*b^2,gg=content(d),f=d/gg);
 clead=pollead(f);polyNext=clead^5*subst(f,x,x/clead);
 redNext=polredbest(polyNext,1);thetaNext=redNext[2];bnNext=bnfinit(redNext[1],1);
 if(!bnfcertify(bnNext),error("base BNF uncertified"));
 sNext=Vec(factor(abs(poldisc(polyNext)))[,1]);prsNext=concat(vector(#sNext,i,idealprimedec(bnNext,sNext[i])));
 my(sunit=bnfunits(bnNext,prsNext),sclass=bnfsunit(bnNext,prsNext)[5]);
 if(sclass[1]!=1,error("S-class substitution requires augmentation"));
 uNext=vector(#sunit[1],i,nfbasistoalg(bnNext,nffactorback(bnNext,sunit[1][i])));
 my(nn=vector(#uNext,i,nfeltnorm(bnNext,uNext[i])),nm=matrix(1+#sNext,#uNext,i,j,if(i==1,nn[j]<0,valuation(nn[j],sNext[i-1])%2)));
 ratNext=concat([-1],sNext);
 my(rm=Mat(vector(#ratNext,j,bnfisunit(bnNext,ratNext[j],sunit)))%2,nk=lift(matker(Mod(nm,2))));
 if(matrank(Mod(rm,2))!=#ratNext||nm*rm%2!=matrix(#ratNext,#ratNext),error("unexpected rational image"));
 my(allm=rm);cmNext=matrix(#uNext,0);
 for(i=1,matsize(nk)[2],my(aa=matconcat([allm,nk[,i]]));if(matrank(Mod(aa,2))>matsize(allm)[2],cmNext=matconcat([cmNext,nk[,i]]);allm=aa));
 dimNext=matsize(cmNext)[2];
 repsNext=vector(2^dimNext,j,my(u=lift(Mod(cmNext,2)*Col(vector(dimNext,k,bittest(j-1,k-1)))));prod(i=1,#u,if(u[i],uNext[i],1)));
 print("FIELD ",[a,b,gg,clead,sNext,#prsNext,#uNext,matrank(Mod(nm,2)),dimNext,vector(dimNext,i,mvNext(cmNext[,i]))]);
}
