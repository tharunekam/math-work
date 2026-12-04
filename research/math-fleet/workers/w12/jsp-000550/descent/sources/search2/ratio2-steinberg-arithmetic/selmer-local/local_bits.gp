read("../../../general/ratio2/classes.gp");read("../../../general/ratio2/pair.gp");read("../../../general/ratio2/shared45.gp");
Mnf=nfinit(p45);if(abs(Mnf.disc)!=disc45,error("marked-matching discriminant"));td=apply(Col,readvec("../projected-transfer/images.jsonl"));Msk=readvec("basis_masks.txt")[1];
{if(#td!=589,error("wrong factors")); if(#Msk!=19,error("wrong basis"));}
localcomponent(pr,jj)={my(p=pr[1],uni=pr[2]);setrand(55123+1000*p+jj);my(md=if(p==2,idealstar(Mnf,idealpow(Mnf,pr,2*pr[3]+1),1,2),nfmodprinit(Mnf,pr)),cy=if(p==2,md.cyc,[2]),sel=select(j->cy[j]%2==0,[1..#cy]),pc=Map(),base=vector(#td));
 for(j=1,#td,
  my(v=idealval(Mnf,td[j],pr),iv);
  if(!mapisdefined(pc,v,&iv),iv=nfeltpow(Mnf,uni,-v);mapput(pc,v,iv));
  my(a=nfeltmul(Mnf,td[j],iv),bits=v%2);
  if(p==2,my(logs=ideallog(Mnf,a,md));for(i=1,#sel,bits+=2^i*(logs[sel[i]]%2)),bits+=2*!issquare(nfmodpr(Mnf,a,md)));base[j]=bits;
 );
 my(out=vector(19,k,my(bb=0,mask=Msk[k]);for(i=1,#td,if(bittest(mask,i-1),bb=bitxor(bb,base[i])));bb));
 return([1+#sel,out]);}
for(ii=1,4,my(p=[3,5,509,2][ii],ds=idealprimedec(Mnf,p));for(j=1,#ds,my(rs=localcomponent(ds[j],j));print("UNITPLACE ",[p,j,rs[1],rs[2]]))); 
