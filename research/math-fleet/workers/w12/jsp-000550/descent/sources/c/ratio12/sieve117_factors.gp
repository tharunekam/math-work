offset117=[0,-polcoef(Qpair,1)/2,-polcoef(Vpair,3)/4,-34/7,38/9];
den117=concat([1,2,3,4,6,7,9],vector(6,i,pairnf.zk[i+1]));
ev117(z,r)=lift(subst(lift(z),y,r));
{
my(nr=0);
forprime(p=7,4000,if(poldisc(pairpoly)%p==0,next);my(rr=polrootsmod(pairpoly,p));
 for(j=1,#rr,my(r=rr[j],cc=iferr(vector(5,i,ev117(polcoef(Vpair,i-1)/de117,r)),E,[]));if(!#cc||cc[5]==0,next);
 my(bs=vector(15,i,ev117(pairnf.zk[i],r)),of=vector(#offset117,i,ev117(offset117[i],r)),den=vector(#den117,i,ev117(den117[i],r)));
 print("FILTER ",[p,lift(r),cc,bs,of,den]);nr++;if(nr==48,break(2))));
}
