read("../../../root/root7-direction/input.gp");
Mn=nfinit(p45);dat=qtwo[2];ec=dat[5];tt=dat[1];
lam45=-(bigroot45+to45(tt*polcoef(Vpair,3)+2*tt^2))/to45(dat[2]);
gb=vector(5,j,to45(polcoef(dat[3],j-1)));eb=vector(3,j,to45([ec.a2,ec.a4,ec.a6][j]));qbase=to45(dat[4]);
signedbit(xx,rr,ee)={my(v=xx-rr);if(!v,v=3*rr^2+2*ee[1]*rr+ee[2]);if(!v,error("singular two-torsion"));return(!issquare(v));}
sig2(t,p,G,q,ee,rr)={
 if(t==p,my(sw);if(!issquare(G[5],&sw),return(0));return(bitor(2^signedbit(2*q*sw,rr,ee),2^signedbit(-2*q*sw,rr,ee))));
 my(z=(9*t-tt)%p);if(!z,return(bitor(1,2^signedbit(G[2]^2/(4*q^2)-G[3],rr,ee))));
 my(g=G[1]+z*(G[2]+z*(G[3]+z*(G[4]+z*G[5]))),w);if(!issquare(g,&w),return(0));
 my(h=2*q^2+G[2]*z,j=2*q*w,k=z^2);
 return(bitor(2^signedbit((h+j)/k,rr,ee),2^signedbit((h-j)/k,rr,ee)));
}
goodHigher(p)={
 my(ws=idealprimedec(Mn,p),ks=idealprimedec(pairnf,p),ss=vector(p+1,j,1),rows=List());
 for(i=1,#ks,my(kv=ks[i]);if(idealval(pairnf,ec.disc,kv)!=0||idealval(pairnf,dat[4],kv)!=0,next);
 my(mk=nfmodprinit(pairnf,kv),gg=vector(5,j,nfmodpr(pairnf,polcoef(dat[3],j-1),mk)));if(!gg[5],next);
 for(t=0,p,if(ss[t+1],my(z=(9*t-tt)%p);if(!issquare(if(t==p,gg[5],gg[1]+z*(gg[2]+z*(gg[3]+z*(gg[4]+z*gg[5]))))),ss[t+1]=0))));
 for(i=1,#ws,my(w=ws[i]);if(idealval(Mn,to45(ec.disc),w)!=0||idealval(Mn,qbase,w)!=0,next);my(md=nfmodprinit(Mn,w));
 my(G=apply(a->nfmodpr(Mn,a,md),gb),ee=apply(a->nfmodpr(Mn,a,md),eb),q=nfmodpr(Mn,qbase,md),rr=nfmodpr(Mn,lam45,md));if(!G[5],next);
 if(rr^3+ee[1]*rr^2+ee[2]*rr+ee[3],error("torsion root"));
 my(bits=rowmask(vector(24,j,my(a=nfmodpr(Mn,Vkn[j],md));if(!a,error("matching class not a unit"));!issquare(a))));
 my(code=rowmask(vector(7,j,hammingweight(bitand(bits,matchBasis[j]))%2)));
 my(sig=vector(p+1,t,if(ss[t],sig2(t-1,p,G,q,ee,rr),0)));
 listput(rows,[i,w.f,code,fromdigits(sig,4)]));
 print("HIGH ",[p,fromdigits(ss,2),Vec(rows)]);
}
for(i=1,#eligiblePrimes,goodHigher(eligiblePrimes[i]));
