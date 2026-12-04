\\ Each candidate is difference of elements in the two sextic fields.
\\ The resultant gives the exact degree-36 field norm.
nI=nfinit(rsix); nO=nfinit(outer6);
listelts(nn,B)={
 my(d=poldegree(nn.pol),w=2*B+1,choices=List());
 for(k=1,w^(d-1)-1,
     my(v=concat([0],vector(d-1,i,(k\w^(i-1))%w-B))~,j=2);
     while(j<=d&&!v[j],j++); if(j>d||v[j]<0,next);
     my(a=nfbasistoalg(nn,v),c=charpoly(a));
     if(poldegree(c)==d&&polisirreducible(c),listput(choices,[v,c])));
 return(Vec(choices))
}
goodnorm(n)={if(!n,return(0));n=abs(n);for(i=1,#s0,n/=s0[i]^valuation(n,s0[i]));return(n==1)}
innerelts=listelts(nI,1);outerelts=listelts(nO,1);
print("TABLE SIZES ",[#innerelts,#outerelts]);
{
 my(count=0);
 for(i=1,#innerelts,for(j=1,#outerelts,forstep(sg=-1,1,2,for(k=-2,2,
   my(a=innerelts[i],b=outerelts[j],bpol=subst(b[2],x,sg*(x-k)),rn=polresultant(a[2],bpol));
   if(goodnorm(rn),count++;print("CAND ",[Vec(a[1]),Vec(b[1]),sg,k,rn]))))));
 print("TOTAL ",count);
}
