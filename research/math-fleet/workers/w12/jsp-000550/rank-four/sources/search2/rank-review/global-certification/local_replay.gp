\\ Recompute from exported polynomial representatives; no BNF or random search.
gens=vector(#rawgens,i,Mod(rawgens[i],P18));
pack43(v)=sum(i=1,#v,(v[i]%2)*2^(i-1));
{
for(i=1,#gens,my(f=idealfactor(MS,gens[i]));for(j=1,matsize(f)[1],if(!setsearch(S,f[j,1].p) && f[j,2]%2,error("not in global domain",i))));
print("MEMBERS ",#gens);
}
{
my(SM=concat(vector(5,i,idealprimedec(MS,S[i]))));
for(i=1,#tests43,my(p=tests43[i][1],j=tests43[i][2],pr=if(p,idealprimedec(MS,p)[j],SM[j]));
  my(vv=vector(#gens,k,idealval(MS,gens[k],pr)),rowv);
  if(!p,rowv=vv,if(vecmax(abs(vv))!=0,error("residue test on nonunit"));rowv=vector(#gens,k,!nfislocalpower(MS,pr,gens[k],2)));
  print("INDEP ",pack43(rowv)));
}
abovev(p,v)=select(w->idealval(MS,up(nfbasistoalg(KS,v[2])),w)>0,idealprimedec(MS,p));
{
for(i=1,#nchecks,my(p=nchecks[i][1],v=idealprimedec(KS,p)[nchecks[i][2]],ws=abovev(p,v),rowv=vector(#gens));
  for(k=1,#gens,for(j=1,#ws,my(w=ws[j],vv=idealval(MS,gens[k],w));if(vv%2 || w.e!=1,error("bad norm witness"));rowv[k]+=!issquare(nfmodpr(MS,gens[k]/p^vv,nfmodprinit(MS,w)))));
  print("NORMCHECK ",pack43(rowv)));
}
modeU=Mod(chgmodel[1],P6); modeR=Mod(chgmodel[2],P6);
recbits(v,ds)={my(col=List());for(j=1,#ds,my(w=ds[j][1],q=idealval(MS,v,w),u=v/ds[j][2]^q);listput(col,q%2);
 if(w.p!=2,listput(col,!issquare(nfmodpr(MS,u,nfmodprinit(MS,w)))),my(g=ds[j][3],vv=ideallog(MS,u,g));for(k=1,#vv,if(g.cyc[k]%2==0,listput(col,vv[k]%2)))));return(Vec(col));}
locdata(w)={my(z=0);if(w.p==2,z=idealstar(MS,idealpow(MS,w,2*(w.e)+1),1));return([w,nfbasistoalg(MS,w[2]),z]);}
{
for(i=1,#absc,
  my(p=absc[i][1],idx=absc[i][2],pr=idealprimedec(KS,p)[idx],ws=abovev(p,pr),ls=absc[i][3]);
  my(ds=vector(#ws,j,locdata(ws[j])));
  my(pts=List());
  for(j=1,#ls,my(xold=modeU^2*Mod(ls[j],P6)+modeR,rhs=subst(c6,t,xold));
    if(!rhs,error("unexpected two-torsion abscissa"));
    if(p==2,if(!nfislocalpower(KS,pr,rhs,2),error("invalid dyadic lift")),my(vv=idealval(KS,rhs,pr),unit=rhs/nfbasistoalg(KS,pr[2])^vv);if(vv%2 || !issquare(nfmodpr(KS,unit,nfmodprinit(KS,pr))),error("invalid odd lift")));
    listput(pts,pack43(recbits(up(xold)-root43v,ds))));
  print("LOCMATRIX ",[p,idx,#recbits(gens[1],ds),Vec(pts),vector(#gens,k,pack43(recbits(gens[k],ds))) ]));
}
