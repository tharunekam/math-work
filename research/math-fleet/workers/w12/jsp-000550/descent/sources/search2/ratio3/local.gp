fieldNext(1,3);
n3=nfinit(bnNext.pol);
S3=[2,3,5,499];

squareQp(v,p)={
 if(v==0,return(1));
 my(w=valuation(v,p),u=v/p^w);
 if(w%2,return(0));
 if(p==2,return(lift(Mod(u,8))==1));
 return(kronecker(lift(Mod(u,p)),p)==1);
}

localdata(p)={
 my(ps=idealprimedec(n3,p));
 return(vector(#ps,i,
   my(w=ps[i],uniformizer=nfbasistoalg(n3,w[2]),g);
   if(idealval(n3,uniformizer,w)!=1,error("bad uniformizer"));
   g=if(p==2,idealstar(n3,idealpow(n3,w,2*(w.e)+1),1),nfmodprinit(n3,w));
   [w,uniformizer,g]));
}

bitsAt(v,ds)={
 my(out=List());
 for(i=1,#ds,
   my(w=ds[i][1],vv=idealval(n3,v,w),un=v/ds[i][2]^vv);
   listput(out,vv%2);
   if(w.p==2,
     my(g=ds[i][3],logs=ideallog(n3,un,g));
     for(j=1,#logs,if(g.cyc[j]%2==0,listput(out,logs[j]%2))),
     listput(out,!issquare(nfmodpr(n3,un,ds[i][3])))));
 return(mvNext(Vec(out)));
}

runlocal(p,xxs)={
 my(ds=localdata(p),rs=if(p==2,[-1,2,5],[p,lift(znprimroot(p))]));
 my(g=vector(dimNext,j,bitsAt(repsNext[1+2^(j-1)],ds)));
 my(B=vector(#rs,j,bitsAt(rs[j],ds)),ss=List());
 print("PLACE ",[p,vector(#ds,i,[ds[i][1].e,ds[i][1].f]),B,g]);
 for(i=1,#xxs,
   my(xx=xxs[i],value=subst(polyNext,x,xx));
   if(!value || !squareQp(value,p),error("no local point above witness"));
   listput(ss,[xx,value,bitsAt(xx-thetaNext,ds)]));
 print("CURVE ",[p,Vec(ss)]);
}

xs3=[[-1,2,-2],[3,-3],[],[1,-1]];
for(j=1,#S3,runlocal(S3[j],xs3[j]));
print("REAL ",vector(dimNext,j,mvNext(vector(2,i,nfeltsign(n3,repsNext[1+2^(j-1)])[i]<0))));
