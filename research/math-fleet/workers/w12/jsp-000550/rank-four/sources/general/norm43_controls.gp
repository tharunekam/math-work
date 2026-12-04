\\ norm43_field.gp required. The ten vectors are independently checked by the Python sieve.
masks43=[0,32780,65650,66669,99425,131180,163936,197633,229394,230413];
deltas43=vector(#masks43,i,prod(j=1,#ug,if(bittest(masks43[i],j-1),ug[j],1)));
prtwo=idealprimedec(bn,2)[1];
dytest(v,w,dig,revv,tw)={
  my(aa=ab2(v,w),bb=ab4(v,w),va=idealval(bn,aa,prtwo),vb=idealval(bn,bb,prtwo),sv=va+2*prtwo.e<prtwo.e*dig,sb=vb+2*prtwo.e<prtwo.e*dig,step=2^dig);
  if(sv && !nfislocalpower(bn,prtwo,aa/tw,2),return(0));
  if(sb && !nfislocalpower(bn,prtwo,bb/tw,2),return(0));
  if(sv || sb,return(1));
  if(dig>=25,error("dyadic depth limit"));
  if(revv,return(dytest(1,w,dig+1,1,tw)||dytest(1,w+step,dig+1,1,tw)),return(dytest(v,1,dig+1,0,tw)||dytest(v+step,1,dig+1,0,tw)));
}
for(i=1,#deltas43,my(tw=deltas43[i]); print("DYADIC ",[masks43[i],dytest(0,1,1,0,tw)||dytest(1,1,1,0,tw)||dytest(1,0,1,1,tw)]));
vv=varhigher("root43",x);
for(q=0,100,for(p=if(q,-200,1),if(q,200,1),if(gcd(p,q)==1 && issquare(81*p^6+192*p^5*q-600*p^3*q^3+192*p*q^5+144*q^6),my(aa=ab2(27*p,q),hits=List());for(i=1,#masks43,if(#nfroots(bn,vv^2-aa/deltas43[i]),listput(hits,masks43[i])));if(#hits!=1,error("global point absent or ambiguous",p,"/",q));print("GLOBAL ",[p,q,Vec(hits)]))));
