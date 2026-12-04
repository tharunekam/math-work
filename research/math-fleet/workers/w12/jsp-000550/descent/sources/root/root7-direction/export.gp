read("../../../root/root7-direction/input.gp");
Mnf=nfinit(p45);if(abs(Mnf.disc)!=disc45,error("wrong maximal order"));
xs=readvec("../../../search2/ratio2-steinberg-arithmetic/projected-transfer/images.jsonl");
dat=qtwo[2];E=dat[5];t0=dat[1];if(t0!=18,error("root7 origin"));
tors=-(bigroot45+to45(t0*polcoef(Vpair,3)+2*t0^2))/to45(dat[2]);
integerp(q,p)={my(v=lift(q.pol));if(type(v)=="t_POL",v=polcoef(v,0));v=lift(v);if(type(v)!="t_INT"||q!=v,error("degree-one embedding"));return(v%p);}
bitUnit(q,p,w,mw)={
 my(b=nfmodpr(Mnf,q,mw));if(b,return(!issquare(b)));
 my(v=idealval(Mnf,q,w));if(v<1,error("unit stripping"));
 b=nfmodpr(Mnf,q/p^v,mw);if(!b,error("not unit part"));return(!issquare(b));
}
localRoot7(p)={
 my(ks=idealprimedec(pairnf,p),mp=idealprimedec(Mnf,p),fields=List());
 for(k=1,#ks,my(pr=ks[k]);if(pr.f!=1,next);my(mk=nfmodprinit(pairnf,pr));
 if(idealval(pairnf,dat[4],pr)!=0||idealval(pairnf,E.disc,pr)!=0,next);
 my(gg=vector(5,j,integerp(nfmodpr(pairnf,polcoef(dat[3],j-1),mk),p)),q=integerp(nfmodpr(pairnf,dat[4],mk),p),ec=vector(3,j,integerp(nfmodpr(pairnf,[E.a2,E.a4,E.a6][j],mk),p)));
 if(!gg[5]||!q,next);
 my(con=to45(nfbasistoalg(pairnf,pr[2])),key=List());
 for(j=1,#mp,my(w=mp[j]);if(w.f!=1||idealval(Mnf,con,w)==0,next);my(mw=nfmodprinit(Mnf,w),rt=integerp(nfmodpr(Mnf,tors,mw),p),tags=0);
 if((rt^3+ec[1]*rt^2+ec[2]*rt+ec[3])%p,error("2-torsion root"));
 for(h=1,24,if(bitUnit(Vkn[h],p,w,mw),tags+=2^(h-1)));
 my(ubit=0);for(h=1,#nonmatchImages,ubit=bitxor(ubit,bitUnit(Col(xs[nonmatchImages[h]+1]),p,w,mw)));
 my(codes=vector(8,h,if(h<=7,hammingweight(bitand(tags,matchBasis[h]))%2,bitxor(hammingweight(bitand(tags,mixedMatch))%2,ubit))));
 listput(key,[rt,rowmask(codes),j]));
 listput(fields,[k,gg,q,ec,Vec(key)]));
 print("KDATA ",[p,Vec(fields)]);
}
for(i=1,#eligiblePrimes,localRoot7(eligiblePrimes[i]));
