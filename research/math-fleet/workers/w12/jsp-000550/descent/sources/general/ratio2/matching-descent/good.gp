Mnf=nfinit(p45);if(abs(Mnf.disc)!=disc45,error("bad maximal order"));
Kroot=vector(2,i,my(dat=qtwo[i],t0=dat[1]);-(bigroot45+to45(t0*polcoef(Vpair,3)+2*t0^2))/to45(dat[2]));
intf(z,p)={my(v=select(i->z==i,[0..p-1]));if(#v!=1,error("not in Fp"));return(v[1]);}
gdata(p)={
 my(kp=select(q->q[4]==1,idealprimedec(pairnf,p)),mp=select(q->q[4]==1,idealprimedec(Mnf,p)),rp=idealprimedec(nf2,p));
 my(rm=vector(#rp,i,nfmodprinit(nf2,rp[i])),rr=vector(#rp,i,nfmodpr(nf2,theta2,rm[i])));
 for(ii=1,2,my(dat=qtwo[ii],t0=dat[1],qq=dat[4],ec=dat[5],ds=List());
  for(t=0,p,my(c=0,h=0);for(j=1,#rp,my(nu=if(t==p,1,9*t-rr[j]),den=t0-rr[j]);if(nu,
    my(sign=!issquare(nu/den));if(rp[j][4]%2,if(sign,c=1,c=if(!c,0,c));h=bitor(h,if(sign,2,1)),if(sign,h=3))));
   if(h!=3,listput(ds,t)));
  print("DIRECTIONS ",[p,ii,Vec(ds)]);
  for(k=1,#kp,my(pr=kp[k],md=nfmodprinit(pairnf,pr),u=to45(nfbasistoalg(pairnf,pr[2])),ww=select(w->idealval(Mnf,u,w)>0,mp));
   my(gg=vector(5,j,intf(nfmodpr(pairnf,polcoef(dat[3],j-1),md),p)),qv=intf(nfmodpr(pairnf,qq,md),p),ee=vector(3,j,intf(nfmodpr(pairnf,[ec.a2,ec.a4,ec.a6][j],md),p)));
   my(rs=vector(#ww,j,my(w=ww[j],mw=nfmodprinit(Mnf,w),z=nfmodpr(Mnf,Kroot[ii],mw));
      [intf(z,p),rowmask(vector(24,k,my(h=nfmodpr(Mnf,Vkn[k],mw));if(h==0,error("global zero at good prime"));!issquare(h)))]));
   print("GOOD ",[p,ii,k,gg,qv,ee,rs])));
}
if(type(goodmax)!="t_INT",goodmax=199); forprime(pp=7,goodmax,if(pp!=509,gdata(pp)));
