{
forprime(q=7,257,
  my(prs=idealprimedec(bn,q));
  for(j=1,#prs,if(prs[j].f!=1,next);
    my(mm=nfmodprinit(bn,prs[j]),row=concat([q],concat(vector(6,i,liftint(nfmodpr(bn,bn.zk[i],mm))),vector(5,i,liftint(nfmodpr(bn,sm43[i],mm))))));
    print("PLACE ",row)));
}
