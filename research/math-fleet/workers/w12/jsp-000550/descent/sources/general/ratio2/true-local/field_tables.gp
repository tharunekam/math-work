Mnf=nfinit(p45);if(abs(Mnf.disc)!=disc45,error("bad order"));
Kroot=vector(2,i,my(dat=qtwo[i],t0=dat[1]);-(bigroot45+to45(t0*polcoef(Vpair,3)+2*t0^2))/to45(dat[2]));
EV45(v,mw)=nfmodpr(Mnf,to45(v),mw);
fixedWp(p,ii,wi,w,dirs)={
 my(mw=nfmodprinit(Mnf,w),ff=w[4],qsize=p^ff,dat=qtwo[ii],ec=dat[5],t0=dat[1],ee=ellinit(vector(5,k,EV45(ec[k],mw))));
 my(lam=nfmodpr(Mnf,Kroot[ii],mw),gg=vector(5,k,EV45(polcoef(dat[3],k-1),mw)),q=EV45(dat[4],mw),aa=gg[5],b=gg[4],c=gg[3],d=gg[2]);
 my(ch=rowmask(vector(24,k,my(z=nfmodpr(Mnf,Vkn[k],mw));if(!z,error("nonunit"));!issquare(z))),gt=ffgen(lam),D=Map(),al=vector(2,k,List()),g0=0*gt);
 my(dic=Map());for(z=0,qsize-1,mapput(dic,sum(k=0,ff-1,((z\p^k)%p)*gt^k),z));
 my(cp=Vec(lift(minpoly(gt))),coef=vector(3,k,mapget(dic,[ee.a2,ee.a4,ee.a6][k])),gene=vector(5,k,mapget(dic,gg[k])));
 print("FIELD ",[p,ii,wi,ff,cp,gene,mapget(dic,q),coef,mapget(dic,lam),ch,dirs]);
}
{
for(k=1,#qdirs,my(p=qdirs[k][1],ii=qdirs[k][2],ds=qdirs[k][3],ps=idealprimedec(Mnf,p),ks=idealprimedec(pairnf,p));
 for(j=1,#ps,my(w=ps[j],ff=w[4]);if(ff<2||p^ff>4200,next);
 my(jk=select(h->idealval(Mnf,to45(nfbasistoalg(pairnf,ks[h][2])),w)>0,[1..#ks]));if(#jk!=1,error("bad contraction"));
 if(ks[jk[1]][4]==ff,fixedWp(p,ii,j,w,ds))));
}
