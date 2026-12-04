localCellMasks(p,h,row,prior)={
 my(ps=idealprimedec(bnNext,p),cts=vector(#ps,i,ctxNext(ps[i])),sh=vector(#ps,i,sum(j=1,i-1,cts[j][4])),rv=row[1],t=row[2]);
 my(rg=if(p==2,[-1,2,5],[p,lift(znprimroot(p))]),sg=vector(#rg,i,sum(j=1,#ps,2^sh[j]*signNext(rg[i],cts[j]))),rs=vector(2^#rg,i,my(z=0);for(j=1,#rg,if(bittest(i-1,j-1),z=bitxor(z,sg[j])));z));
 my(cl=vector(#prior,i,sum(j=1,#ps,2^sh[j]*signNext(repsNext[1+prior[i]],cts[j]))),alpha=if(rv,clead-t*thetaNext,clead*t-thetaNext),yes=0,sig=0);
 for(j=1,#ps,my(v=idealval(bnNext,alpha,ps[j]),vscale=idealval(bnNext,if(rv,thetaNext,clead),ps[j]),rad=h*ps[j].e+vscale-if(p==2,2*ps[j].e,0));if(v<rad,yes+=2^sh[j]*(2^cts[j][4]-1);sig+=2^sh[j]*signNext(alpha,cts[j])));
 return(select(i->sum(j=1,#rs,!bitand(yes,bitxor(sig,bitxor(rs[j],cl[i])))),[1..#prior]));
}

read("../mask40/cells7.gp");lcSix=[0,3,40,43];
for(i=1,#listOdd,my(c=listOdd[i],v=localCellMasks(7,c[2],[c[1],c[3],c[4]],lcSix));print("ROOT7 ",[c,vector(#v,j,lcSix[v[j]])]));
