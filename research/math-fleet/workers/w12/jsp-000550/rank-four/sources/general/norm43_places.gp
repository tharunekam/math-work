\\ Read norm43_field.gp first in the same GP process.
basiscolumns(primes43,ctx43,uniform43,good43)={
  my(mat=vector(#ug),jj,vv,red43,unit43,dd);
  for(ii=1,#ug,dd=0;
    for(j=1,#primes43,
      vv=if(good43,0,idealval(bn,ug[ii],primes43[j]));
      dd+=2^(2*j-2)*(vv%2);
      if(primes43[j].p!=2,
        unit43=if(vv==0,ug[ii],ug[ii]/uniform43[j]^vv);
        red43=nfmodpr(bn,unit43,ctx43[j]);
        if(red43==0,error("zero reduced unit"));
        dd+=2^(2*j-1)*(!issquare(red43))));
    mat[ii]=dd);return(mat);
}
satvalue(z,pr,md,un,dig)={
  my(vv,rr);if(z==0,return(-1));
  vv=idealval(bn,z,pr);if(vv>=pr.e*dig,return(-1));
  if(pr.p==2,return(vv%2));
  rr=nfmodpr(bn,z/un^vv,md);if(rr==0,error("nonunit"));
  return(vv%2+2*(!issquare(rr)));
}
badbranch(v,w,dep,reverse43,pp,prs,cts,us)={
  my(a2=ab2(v,w),b4=ab4(v,w),found=1,z=0,c,d,nexts=List(),inc=pp^dep);
  for(j=1,#prs,
    c=satvalue(a2,prs[j],cts[j],us[j],dep);
    d=satvalue(b4,prs[j],cts[j],us[j],dep);
    if(c>=0 && d>=0 && c!=d,return([]));
    if(c<0 && d<0,found=0,z+=4^(j-1)*max(c,d)));
  if(found,return([z]));
  if(dep>=24,error("depth limit at ",pp));
  for(i=0,pp-1,listput(nexts,if(reverse43,badbranch(1,w+i*inc,dep+1,1,pp,prs,cts,us),badbranch(v+i*inc,1,dep+1,0,pp,prs,cts,us))));
  return(Set(concat(Vec(nexts))));
}
badplace(pp)={
  my(prs=idealprimedec(bn,pp),cts=vector(#prs,i,nfmodprinit(bn,prs[i])),us=vector(#prs,i,nfbasistoalg(bn,prs[i][2])),bb,allv=List());
  bb=basiscolumns(prs,cts,us,0);
  for(i=0,pp-1,listput(allv,badbranch(i,1,1,0,pp,prs,cts,us)));
  listput(allv,badbranch(1,0,1,1,pp,prs,cts,us));
  print("PLACE ",[pp,bb,Set(concat(Vec(allv)))]);
}
fcenter(h)=h*(h*h-1)*(h*h-4);
goodplace(pp)={
  my(prs=idealprimedec(bn,pp),cts=vector(#prs,i,nfmodprinit(bn,prs[i])),bb,allv=List(),dirs=vector(pp),tab=vector(pp,i,List()),a2,b4,rr,cc,dd,jj);
  bb=basiscolumns(prs,cts,[],1);listput(allv,0);
  dirs[1+36%pp]=1;
  for(y0=0,pp-1,listput(tab[1+(3*fcenter(y0))%pp],y0));
  for(x0=1,pp-1,jj=tab[1+(4*fcenter(x0))%pp]; for(z0=1,#jj,dirs[1+lift(Mod(27*jj[z0],pp)/x0)]=1));
  for(h=0,pp-1,if(dirs[1+h],
    a2=ab2(h,1);b4=ab4(h,1);dd=0;
    for(j=1,#prs,rr=nfmodpr(bn,a2,cts[j]);cc=nfmodpr(bn,b4,cts[j]);if(rr==0,rr=cc);if(rr==0,error("bad factors at good prime"));
      dd+=2^(2*j-1)*(!issquare(rr)));
    listput(allv,dd)));
  print("PLACE ",[pp,bb,Set(Vec(allv))]);
}
for(j=1,#qs,badplace(qs[j]));
forprime(pp=11,500,if(pp!=181,goodplace(pp)));
