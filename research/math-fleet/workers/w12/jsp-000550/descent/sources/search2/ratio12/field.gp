default(realprecision,80);
mvNext(v)=sum(i=1,#v,2^(i-1)*v[i]);
fieldNext(a,b)={
 if([a,b]!=[1,12],error("wrong normalized ratio"));
 my(disc=9*x^6+192*x^5-600*x^3+192*x+1296);
 polyNext=81*subst(disc,x,x/3);
 if(pollead(polyNext)!=1 || poldisc(polyNext)==0,error("wrong genus-two equation"));
 my(red=polredbest(polyNext,1));thetaNext=red[2];bnNext=bnfinit(red[1],1);
 if(bnfcertify(bnNext)!=1||bnNext.no!=1||bnNext.sign!=[2,2],error("uncertified base"));
 if(minpoly(thetaNext)!=polyNext || -thetaNext!=(Mod(x,red[1])+1)^2,error("bad root or basepoint"));
 sNext=Vec(factor(abs(poldisc(polyNext)))[,1]);
 if(sNext!=[2,3,5,11,13,71,401],error("unexpected support"));
 prsNext=concat(vector(#sNext,i,idealprimedec(bnNext,sNext[i])));
 my(sunits=bnfunits(bnNext,prsNext),basis=vector(#sunits[1],j,nfbasistoalg(bnNext,nffactorback(bnNext,sunits[1][j]))));
 my(norms=apply(z->nfeltnorm(bnNext,z),basis),nm=matrix(8,#basis,i,j,if(i==1,norms[j]<0,valuation(norms[j],sNext[i-1])%2)));
 my(scalars=concat([-1],sNext),sv=vector(8,j,bnfisunit(bnNext,scalars[j],sunits)),rm=Mat(sv)%2,nk=lift(matker(Mod(nm,2))));
 for(j=1,8,if(prod(i=1,#basis,basis[i]^sv[j][i])!=scalars[j],error("nonexact rational scalar expression")));
 if(#basis!=21||matrank(Mod(nm,2))!=6||matrank(Mod(rm,2))!=8||nm*rm%2!=matrix(8,8),error("wrong global dimensions"));
 my(allm=rm,cm=matrix(#basis,0));for(i=1,matsize(nk)[2],my(aa=matconcat([allm,nk[,i]]));if(matrank(Mod(aa,2))>matsize(allm)[2],cm=matconcat([cm,nk[,i]]);allm=aa));
 dimNext=matsize(cm)[2]; repsNext=vector(2^dimNext,m,my(v=lift(Mod(cm,2)*Col(vector(dimNext,j,bittest(m-1,j-1)))));prod(j=1,#basis,if(v[j],basis[j],1)));
 if(dimNext!=7,error("wrong ambient"));
 print("MODEL ",[Vecrev(polyNext),Vecrev(red[1]),Vecrev(lift(thetaNext))]);
 print("NORM ",vector(#basis,j,mvNext(nm[,j])));
 print("RATIONAL ",vector(8,j,mvNext(rm[,j])));
 print("BASIS ",vector(7,j,my(z=lift(repsNext[1+2^(j-1)]),coeffs=vector(6,i,polcoef(z,i-1)),d=denominator(coeffs));[d,d*coeffs]));
 print("GLOBAL ",[bnNext.disc,bnNext.sign,bnNext.no,#prsNext,#basis,matrank(Mod(nm,2)),matrank(Mod(rm,2)),dimNext,vector(dimNext,j,mvNext(cm[,j]))]);
}

galois12()={
 my(ps=List(),types=[[6],[1,5],[1,2,3]]);
 for(j=1,3,forprime(p=7,300,if(poldisc(polyNext)%p==0,next);
   my(deg=apply(poldegree,Vec(factormod(polyNext,p)[,1])));
   if(deg==types[j],listput(ps,[p,deg]);break)));
 print("TYPES ",Vec(ps));
}
