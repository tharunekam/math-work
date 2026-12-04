Mnf=nfinit(p45);if(abs(Mnf.disc)!=disc45,error("bad order"));
Kroot=vector(2,i,my(dat=qtwo[i],t0=dat[1]);-(bigroot45+to45(t0*polcoef(Vpair,3)+2*t0^2))/to45(dat[2]));
EV45(v,mw)=nfmodpr(Mnf,to45(v),mw);
fixedWp(p,ii,wi,w,dirs)={
 my(mw=nfmodprinit(Mnf,w),ff=w[4],qsize=p^ff,dat=qtwo[ii],ec=dat[5],t0=dat[1],ee=ellinit(vector(5,k,EV45(ec[k],mw))));
 my(lam=nfmodpr(Mnf,Kroot[ii],mw),gg=vector(5,k,EV45(polcoef(dat[3],k-1),mw)),q=EV45(dat[4],mw),aa=gg[5],b=gg[4],c=gg[3],d=gg[2]);
 my(ch=rowmask(vector(24,k,my(z=nfmodpr(Mnf,Vkn[k],mw));if(!z,error("nonunit"));!issquare(z))),gt=ffgen(lam),D=Map(),al=vector(2,k,List()),g0=0*gt);
 for(j=1,#dirs,my(t=dirs[j],ww,pp,xx,yy,z,rhs);
  if(t==p,if(issquare(aa,&ww),forstep(sg=-1,1,2,my(s=sg*ww);pp=[2*q*s,q*b+d*s];if(!ellisoncurve(ee,pp),error("infinite chart"));mapput(D,pp,t))),
   z=9*t-t0+g0;rhs=sum(k=1,5,gg[k]*z^(k-1));
   if(issquare(rhs,&ww),forstep(sg=-1,1,2,my(s=sg*ww);if(z==0,if(s==q,pp=[0],xx=d^2/(4*q^2)-c;pp=[xx,(-d*xx-2*q^2*b)/(2*q)]),
     xx=(2*q*(s+q)+d*z)/z^2;yy=((xx^2-4*q^2*aa)*z-d*xx-2*q^2*b)/(2*q);pp=[xx,yy]);
    if(!ellisoncurve(ee,pp),error("finite chart"));mapput(D,pp,t)))));
 my(nt=1,dr,ot);if(mapisdefined(D,[0],&dr),listput(al[1],dr));
 for(idx=0,qsize-1,my(xx=sum(k=0,ff-1,((idx\p^k)%p)*gt^k),rhs=xx^3+ee.a2*xx^2+ee.a4*xx+ee.a6,yy);
 if(issquare(rhs,&yy),my(v=if(xx==lam,3*lam^2+2*ee.a2*lam+ee.a4,xx-lam),class=1+!issquare(v));if(!v,error("singular torsion root"));
  forstep(sg=-1,1,2,if(sg==1&&!yy,next);nt++;my(pt=ellmul(ee,[xx,sg*yy],2));if(mapisdefined(D,pt,&dr),listput(al[class],dr)))));
 if(nt!=ellcard(ee),error("elliptic point count ",[p,ff,nt,ellcard(ee)]));
 print("HIGH ",[p,ii,wi,ff,ch,Set(al[1]),Set(al[2])])
}
{
for(k=1,#qdirs,my(p=qdirs[k][1],ii=qdirs[k][2],ds=qdirs[k][3],ps=idealprimedec(Mnf,p),ks=idealprimedec(pairnf,p));
 for(j=1,#ps,my(w=ps[j],ff=w[4]);if(ff<2||p^ff>4200,next);
 my(jk=select(h->idealval(Mnf,to45(nfbasistoalg(pairnf,ks[h][2])),w)>0,[1..#ks]));if(#jk!=1,error("bad contraction"));
 if(ks[jk[1]][4]==ff,fixedWp(p,ii,j,w,ds))));
}
