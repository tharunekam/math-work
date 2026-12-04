ctxNext(pr)={my(p=pr.p,un=nfbasistoalg(bnNext,pr[2]),ct);if(idealval(bnNext,un,pr)!=1,error("wrong uniformizer"));if(p==2,ct=idealstar(bnNext,idealpow(bnNext,pr,2*pr[3]+1),1,2),ct=nfmodprinit(bnNext,pr));return([pr,un,ct,if(p==2,1+#ct.cyc,2)]);}
signNext(z,ct)={my(pr=ct[1],v=idealval(bnNext,z,pr),un=z/ct[2]^v);return(v%2+if(pr.p==2,2*mvNext(Vec(ideallog(bnNext,un,ct[3]))%2),2*!issquare(nfmodpr(bnNext,un,ct[3]))));}
d2Next(z)=if(z%2,1,if(z%4,3,2));
d3Next(z)=if(z%3,1,0);
scaleNext(p,m,t,rev)={
 my(u=if(rev,t,1),v=if(rev,1,t),a=anext,b=bnext,c4=(a*v^5-b*u^5)%m,c2=-5*(a*v^3-b*u^3)%m,c0=4*(a*v-b*u)%m,vd=valuation(b,p)-valuation(a,p));
 for(k=0,m-1,if(((c4*k^2+c2)*k^2+c0)%m==0&&if(p==2,d2Next(k*v)-d2Next(k*u)==vd,if(p==3,d3Next(k*v)-d3Next(k*u)==vd,1)),return(1)));
 return(0)
}
locNext(p,h,prior)={
 my(ps=idealprimedec(bnNext,p),cts=vector(#ps,i,ctxNext(ps[i])),sh=vector(#ps,i,sum(j=1,i-1,cts[j][4])),m=p^h);
 my(rg=if(p==2,[-1,2,5],[p,lift(znprimroot(p))]),sg=vector(#rg,i,sum(j=1,#ps,2^sh[j]*signNext(rg[i],cts[j]))),rs=vector(2^#rg,i,my(z=0);for(j=1,#rg,if(bittest(i-1,j-1),z=bitxor(z,sg[j])));z));
 my(cl=vector(#prior,i,sum(j=1,#ps,2^sh[j]*signNext(repsNext[1+prior[i]],cts[j]))),keep=vector(#prior),dirs=0);
 for(rv=0,1,for(t=0,m-1,if(rv&&t%p,next);if(!scaleNext(p,m,t,rv),next);dirs++;
   my(alpha=if(rv,clead-t*thetaNext,clead*t-thetaNext),yes=0,sig=0);
   for(j=1,#ps,my(v=idealval(bnNext,alpha,ps[j]),vscale=idealval(bnNext,if(rv,thetaNext,clead),ps[j]),rad=h*ps[j].e+vscale-if(p==2,2*ps[j].e,0));
     if(v<rad,yes+=2^sh[j]*(2^cts[j][4]-1);sig+=2^sh[j]*signNext(alpha,cts[j])));
   for(k=1,#prior,if(!keep[k],for(j=1,#rs,if(!bitand(yes,bitxor(sig,bitxor(rs[j],cl[k]))),keep[k]=1;break))))));
 my(ret=List());for(i=1,#prior,if(keep[i],listput(ret,prior[i])));ret=Vec(ret);
 print("LOCAL ",[anext,bnext,p,h,dirs,ret]);return(ret)
}
