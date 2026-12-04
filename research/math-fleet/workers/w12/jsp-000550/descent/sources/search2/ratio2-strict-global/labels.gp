read("../ratio2-steinberg-arithmetic/field.gp");
match43=[[[1, 2], [3, 4], [5, 6]], [[1, 2], [3, 5], [4, 6]], [[1, 2], [3, 6], [4, 5]], [[1, 3], [2, 4], [5, 6]], [[1, 3], [2, 5], [4, 6]], [[1, 3], [2, 6], [4, 5]], [[1, 4], [2, 3], [5, 6]], [[1, 4], [2, 5], [3, 6]], [[1, 4], [2, 6], [3, 5]], [[1, 5], [2, 3], [4, 6]], [[1, 5], [2, 4], [3, 6]], [[1, 5], [2, 6], [3, 4]], [[1, 6], [2, 3], [4, 5]], [[1, 6], [2, 4], [3, 5]], [[1, 6], [2, 5], [3, 4]]];
pent43=[[1, 5, 9, 11, 13], [1, 6, 8, 10, 14], [2, 4, 8, 12, 13], [2, 6, 7, 11, 15], [3, 4, 9, 10, 15], [3, 5, 7, 12, 14]];
ovals43(rr)={my(mm=vector(15,j,sum(i=1,3,rr[match43[j][i][1]]*rr[match43[j][i][2]])),pt=vector(6,j,sum(i=1,5,mm[pent43[j][i]]^3)));return([mm,pt]);}

ov=ovals43(polroots(fi))[2];outerraw=round(real(prod(j=1,6,x-ov[j])));omap=lift(polredbest(outerraw,1)[2]);
ai=lift(subst(lift(raw[2]),x,rr[2]));ao=lift(subst(lift(raw[3]),x,rr[2]));zi=vector(36,j,lift(nfbasistoalg(nf,matid(36)[,j])));
ac=Mod(ai,nf.pol);oc=Mod(ao,nf.pol);qraw=subst(omap,x,oc);
masks(p)={
 setrand(p);
 my(ds=factormod(fi,p),deg=lcm(vector(matsize(ds)[1],i,poldegree(ds[i,1]))),ff=ffgen([p,deg],'v),ri=polrootsmod(fi,ff));
 if(#ri!=6,return([]));my(av=ovals43(ri)[2]);if(#Set(av)!=6,return([]));
 my(dec=idealprimedec(nf,p),out=vector(#dec),total=0);
 for(j=1,#dec,
  my(pr=dec[j],mp=nfmodprinit(nf,pr,'z),ux=nfmodpr(nf,ac,mp),uy=nfmodpr(nf,qraw,mp),em=ffembed(ux,ff),arr=ffmap(em,[ux,uy]),mask=0);
  for(t=1,pr.f,
   my(fiidx=select(i->ri[i]==arr[1],[1..6]),foidx=select(i->av[i]==arr[2],[1..6]));
   if(#fiidx!=1||#foidx!=1,error("coordinate mapping"));
   mask=bitor(mask,2^(6*(fiidx[1]-1)+foidx[1]-1));arr=vector(2,i,arr[i]^p);
  );
  if(hammingweight(mask)!=pr.f||bitand(total,mask),error("fiber overlap"));total=bitor(total,mask);out[j]=mask;
 ); if(total!=2^36-1,error("missing residue embeddings"));return(out);
}
qs=Set(concat(apply(z->apply(q->q[1],z[3]),readvec("principals.jsonl"))));for(i=1,#qs,my(p=qs[i]);print([p,masks(p)]));
