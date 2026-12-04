hits=List(); errs=List();
{
forprime(q=7,101,if(poldisc(pairpoly)%q,
 my(re=polrootsmod(pairpoly,q));
 for(j=1,#re,my(r=re[j],ee=qtwo[1][5],co=vector(5,k,subst(lift(ee[k]),y,r)),ef=ellinit(co,q),aa=ellap(ef),z=aa^2-4*q);
 listput(hits,[q,lift(r),aa,z]))));
forprime(l=3,101,my(piv=0);for(i=1,#hits,if(hits[i][1]!=l&&kronecker(hits[i][4],l)==-1,piv=i;break));if(piv,print("NO ISOGENY ",[l,hits[piv]]),listput(errs,l)));
print("UNCHECKED ",Vec(errs));
}
