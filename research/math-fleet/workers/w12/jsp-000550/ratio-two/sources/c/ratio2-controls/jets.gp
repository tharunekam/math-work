\\ Load the field, elliptic models, and mapped control points before this file.
if(type(pRun)!="t_INT",pRun=701);
precRun=20;
res2j(z,h)={if(padicprec(z,pRun)<h,error("precision short"));return(lift(Mod(z,pRun^h)))};
emb2j(z,root)=subst(lift(z),y,root)+O(pRun^precRun);
mu2j(ec,pt,nn)={
 my(R=ellmul(ec,pt,nn));if(#R==1,return(0));my(z=-R[1]/R[2]);if(valuation(z,pRun)<1,error("kernel"));return(res2j(z/(pRun*nn),2))
}
ff2j(poly,t)=subst(poly,x,t);
map2j(g,q,dat0,ec,T,w)={
 my(z=T-dat0,a=polcoef(g,4),b=polcoef(g,3),d=polcoef(g,1));
 if(z==0,if(res2j(w-q,1)==0,return([0]),my(X=d^2/(4*q^2)-polcoef(g,2));return([X,(-d*X-2*q^2*b)/(2*q)])));
 my(X=(2*q*(w+q)+d*z)/z^2,Y=((X^2-4*q^2*a)*z-d*X-2*q^2*b)/(2*q));
 return([X,Y])
}
project2j(k)={
 my(dat=qtwo[k],index=if(k==1,4,7),T0=dat[1],roots=polrootspadic(pairpoly,pRun,precRun),embs=List(),live=vector(pRun+1,i,1));
 for(i=1,#roots,
   my(rr=roots[i],g=sum(j=0,4,emb2j(polcoef(dat[3],j),rr)*x^j),a=polcoef(g,4),q=emb2j(dat[4],rr),ec=ellinit(vector(5,j,emb2j(dat[5][j],rr)),pRun+O(pRun^precRun)),ef=ellinit(vector(5,j,res2j(ec[j],1)),pRun),nn=ellcard(ef),ct=ellcontrols2[k]);
   if(nn%pRun==0||valuation(ec.disc,pRun)||valuation(a,pRun)||valuation(q,pRun),error("bad chart/reduction"));
   my(L=vector(#ct,j,mu2j(ec,vector(2,v,emb2j(ct[j][v],rr)),nn)));
   print("ELOG ",[index,i,res2j(rr,1),nn,L]);
   listput(embs,[g,a,q,ec,nn,L]);
   my(f=Mod(1,pRun)*sum(j=0,4,res2j(polcoef(g,j),1)*x^j));
   for(r=0,pRun-1,if(live[1+r]&&!issquare(ff2j(f,r-T0)),live[1+r]=0));
   if(!issquare(Mod(res2j(a,1),pRun)),live[pRun+1]=0));
 for(r=0,pRun,if(!live[1+r],next);
  for(i=1,#roots,
   my(g=embs[i][1],a=embs[i][2],q=embs[i][3],ec=embs[i][4],nn=embs[i][5],L=embs[i][6],d=polcoef(g,1),b=polcoef(g,3),ws,pt,di,e,phi,T,gr,tag,mus,base);
   if(r==pRun,
     ws=sqrt(a);forstep(sg=-1,1,2,my(w=sg*ws);pt=[2*q*w,q*b+d*w];di=2*w;e=b-4*T0*a;
       print("QJET ",[index,i,r,res2j(w,1),0,res2j(di,2),res2j(e,1),mu2j(ec,pt,nn)])),
     T=if((r-T0)%pRun==0,T0,r);gr=ff2j(g,T-T0);
     if(res2j(gr,1)==0,
       my(xx=T+O(pRun^precRun));for(h=1,6,xx-=ff2j(g,xx-T0)/ff2j(deriv(g),xx-T0)); if(valuation(ff2j(g,xx-T0),pRun)<10,error("non-simple branch lift"));
       pt=map2j(g,q,T0,ec,xx,0);mus=mu2j(ec,pt,nn);if((2*mus-L[1])%pRun^2,error("branch doubling"));
       print("QJET ",[index,i,r,0,res2j((xx-r)/pRun,2),0,res2j(ff2j(deriv(g),xx-T0),1),mus]),
       ws=sqrt(gr);forstep(sg=-1,1,2,my(w=sg*ws);pt=map2j(g,q,T0,ec,T,w);di=-2*w;e=ff2j(deriv(g),T-T0);
         print("QJET ",[index,i,r,res2j(w,1),res2j((T-r)/pRun,2),res2j(di,2),res2j(e,1),mu2j(ec,pt,nn)]))))));
 print("DIRECTIONS ",[index,pRun,#roots,sum(r=1,#live,live[r])]);
}
project2j(1);project2j(2);
