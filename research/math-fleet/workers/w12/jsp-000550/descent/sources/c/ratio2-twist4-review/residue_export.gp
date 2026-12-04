En=nfinit(p45);mReview=[10018860,11043092,0,9625876];
targetReview=vector(4,j,prod(i=1,24,if(bittest(mReview[j],i-1),Vkn[i],1)));
lamReview=-(bigroot45+to45(-18*polcoef(Vpair,3)+2*18^2))/to45(qtwo[1][2]);
encodeFF(v)=Vecrev(Vec(liftall(v.pol)));
dumpResidues(p)={
 my(k=ffgen(ffinit(p,lcm(Vec(apply(poldegree,factormod(poly2,p)[,1])))),'z),pr=idealprimedec(En,p),dat=List());
 for(i=1,#pr,my(md=nfmodprinit(En,pr[i]),emb=ffembed(ffgen(nfmodpr(En,1,md)),k),re=v->encodeFF(ffmap(emb,nfmodpr(En,v,md))));
 listput(dat,[pr[i][4],re(to45(qtwo[1][4])),re(lamReview),vector(5,h,re(to45(polcoef(Vpair,h-1)))),vector(4,h,re(targetReview[h]))]));
 print("RESIDUE DATA ",[p,Vecrev(Vec(liftall(k.mod))),apply(encodeFF,polrootsmod(poly2,k)),Vec(dat)]);
}
for(i=1,8,dumpResidues([17,53,59,61,127,367,823,853][i]));
