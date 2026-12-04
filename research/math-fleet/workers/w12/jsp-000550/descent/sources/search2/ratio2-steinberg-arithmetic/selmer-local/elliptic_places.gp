read("../../../general/ratio2/classes.gp");read("../../../general/ratio2/pair.gp");read("../../../general/ratio2/shared45.gp");read("../../../general/ratio2/outer_fields.gp");
read("../../../general/ratio2/matching-descent/global.gp");read("../../../general/ratio2/matching-descent/odd_witnesses.gp");read("../../../general/ratio2/matching-descent/dyadic_witnesses.gp");
\\ Independent deterministic local-basis replay, using exact local solubility;
\\ no sampled or assumed-known points are accepted without checking.
Kroot=vector(2,i,my(dat=qtwo[i],t0=dat[1]);-(bigroot45+to45(t0*polcoef(Vpair,3)+2*t0^2))/to45(dat[2]));
Mnf=nfinit(p45);if(abs(Mnf.disc)!=disc45,error("incorrect maximal order"));
rowsp=vector(2,i,matrix(0,24));
sqdata(pr)={my(p=pr[1],dlist=idealprimedec(Mnf,p),idx=select(i->dlist[i]==pr,[1..#dlist]));if(#idx!=1,error("prime ordering"));setrand(55123+1000*p+idx[1]);my(u=nfbasistoalg(Mnf,pr[2]),id=if(pr[1]==2,idealstar(Mnf,idealpow(Mnf,pr,2*pr[3]+1),1,2),nfmodprinit(Mnf,pr)));return([pr,u,id])}
sqbits(a,d)={my(w=d[1],v=idealval(Mnf,a,w),u=a/d[2]^v,s);if(w[1]==2,my(ll=Vec(ideallog(Mnf,u,d[3])),cy=d[3].cyc);s=concat(vector(#ll,i,if(cy[i]%2,[],[ll[i]%2]))),s=[!issquare(nfmodpr(Mnf,u,d[3]))]);return(concat([v%2],s))}
columns(a,ds)=concat(vector(#ds,j,sqbits(a,ds[j])));
vtable(p,pi)={my(kk=idealprimedec(pairnf,p)[pi],tr=to45(nfbasistoalg(pairnf,kk[2])),mp=select(q->idealval(Mnf,tr,q)>0,idealprimedec(Mnf,p)));return(vector(#mp,j,sqdata(mp[j])));}
testset(r) = {
 my(i=r[1],p=r[2],pi=r[3],kk=idealprimedec(pairnf,p)[pi],u=nfbasistoalg(pairnf,kk[2]));
 my(ds=vtable(p,pi),rankwant=#ds-1+if(p==2,kk[3]*kk[4],0),ee=qtwo[i][5],ch=elllocalred(ee,kk)[3],E=ellchangecurve(ee,ch),theta=(Kroot[i]-to45(ch[2]))/to45(ch[1])^2);
 my(gg=Mat(vector(24,j,Col(columns(Vkn[j],ds)))),m=matrix(0,matsize(gg)[1]),xs=r[4]);
 if(#xs!=rankwant,error("wrong number of witnesses"));
 for(j=1,#xs,my(a=if(p==2,my(z=xs[j][2],val=xs[j][1]);if(z,sum(k=0,logint(z,2),bittest(z,k)*u^k)*u^val,0),Mod(xs[j],pairpoly)));
  my(rhs=4*a^3+E.b2*a^2+2*E.b4*a+E.b6,ok);
  if(!rhs,error("branch witness without separate evaluation"));
  if(p==2,ok=nfislocalpower(pairnf,kk,rhs,2),my(v=idealval(pairnf,rhs,kk));ok=!(v%2)&&issquare(nfmodpr(pairnf,rhs/u^v,nfmodprinit(pairnf,kk))));
  if(!ok,error("witness not locally on elliptic curve: ",[i,p,pi,j]));
  m=matconcat([m;Mat(columns(to45(a)-theta,ds))]));
 if(matrank(Mod(m,2))!=rankwant,error("local image basis deficient: ",[i,p,pi]));
 my(primes=idealprimedec(Mnf,p),idx=vector(#ds,j,my(ix=select(k->primes[k]==ds[j][1],[1..#primes]));if(#ix!=1,error("prime ID"));ix[1]),dims=vector(#ds,j,if(p==2,1+#select(h->h%2==0,ds[j][3].cyc),2)),rhs=vector(matsize(m)[1],j,rowmask(Vec(m[j,]))),gx=vector(24,j,rowmask(Vec(gg[,j]))));print("PLACE ",[i,p,pi,idx,dims,rhs,gx]);
}
for(j=1,#oddwits,testset(oddwits[j]));for(j=1,#smallwits,testset(smallwits[j]));

read("../../../general/ratio2/matching-descent/real.gp");
