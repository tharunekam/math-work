\\ Prepare Minkowski-reduced bases of A^-2 for integral ideals of bounded norm.
capNorm43=120;
intres43(z,q)={for(m=0,q-1,if(z==m,return(m)));error("residue outside prime field");}
emb43=matrix(6,6,r,j,my(z=nfeltembed(bn,bn.zk[j])[(r+1)\2]);if(r%2,real(z),imag(z)));
redbasis43(ide)={
  my(basis=idealinv(bn,idealpow(bn,ide,2)),em=emb43*basis);
  return(basis*qflll(round(10^30*em)));
}
{
my(ids=ideallist(bn,capNorm43),num=0,prdata=List());
forprime(q=7,257,my(prs=idealprimedec(bn,q));
  for(j=1,#prs,if(prs[j].f!=1,next);my(mm=nfmodprinit(bn,prs[j]));listput(prdata,[q,vector(6,k,intres43(nfmodpr(bn,bn.zk[k],mm),q)),vector(5,k,intres43(nfmodpr(bn,sm43[k],mm),q))])));
for(n=1,capNorm43,for(h=1,#ids[n],my(ide=ids[n][h],bb=redbasis43(ide),bd=denominator(bb));num++;
  print("IDEAL ",[num,n,h,bd,vector(6,i,Vec((bd*bb)[,i]))]);
  for(k=1,#prdata,my(q=prdata[k][1]);if(n%q==0,next);my(bas=prdata[k][2],aa=prdata[k][3],newbas=vector(6,j,lift(Mod((bas*bb[,j]),q))));print("F ",concat([num,q],concat(newbas,aa))))));
}
