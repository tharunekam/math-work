\\ Extra root audit: signs certified by rational Sturm intervals, not floats.
certifyRealFisher()={my(ans=proveProduct(F,[8404992,10649644,2277420]),tt=F[1][8],
 vals=[polcoef(ans[4],0,tt),ans[3],polcoef(ans[2],0,tt)],ps=apply(v->lift(v),vals),
 base=bf.pol,rr=bf.roots,certs=List(),productSign=1);
 if(bf.sign[1]!=3||polsturm(base)!=3,error("real-place coverage"));
 for(j=1,3,my(z=floor(real(rr[j])*256),lo=(z-1)/256,hi=(z+2)/256,ok=0,iterations=0);
  if(!subst(base,variable(base),lo)||!subst(base,variable(base),hi)||polsturm(base,[lo,hi])!=1,error("initial real isolator"));
  while(!ok,ok=1;for(i=1,3,if(!ps[i]||!subst(ps[i],variable(base),lo)||!subst(ps[i],variable(base),hi)||
    (poldegree(ps[i])>0&&polsturm(ps[i],[lo,hi])),ok=0));
   if(!ok,my(mid=(lo+hi)/2);if(!subst(base,variable(base),mid),error("unexpected rational field root"));
    if(polsturm(base,[lo,mid])==1,hi=mid,lo=mid);iterations++));
  my(sgn=vector(3,i,sign(subst(ps[i],variable(base),(lo+hi)/2))));
  if(sgn[1]!=1||sgn!=vector(3,i,nfeltsign(bf,vals[i],j)),error("independent real signs"));
  my(localSign=if(sgn[2]<0&&sgn[3]<0,-1,1));productSign*=localSign;
  listput(certs,[j,numerator(lo),denominator(lo),numerator(hi),denominator(hi),sgn,localSign,iterations]));
 for(i=1,3,for(j=i+1,3,my(a=certs[i],b=certs[j]);if(!(a[4]/a[5]<b[2]/b[3]||b[4]/b[5]<a[2]/a[3]),error("real isolators overlap"))));
 print("ROOT REAL STURM ",[Vec(certs),productSign]);
 my(P=idealprimedec(bf,2)[1],pi=nfbasistoalg(bf,P[2]),st=idealstar(bf,idealpow(bf,P,2*P[3]+1),1,2));
 if(P[3]!=12||P[4]!=1||idealval(bf,pi,P)!=1||st.no!=2^13||st.cyc!=vector(13,i,2),error("dyadic squareclass dimensions"));
 print("ROOT DYADIC DIMENSION ",[P[3],P[4],st.no,#st.cyc]);
}
certifyRealFisher();
