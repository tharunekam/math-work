\\ Match the fixed previous control list against the sixteen root Kummer classes.
allratC=vector(32,j,prod(i=1,5,if(bittest(j-1,i-1),rat2[i],1)));
varC=varhigher("sqrt_control",x);
{
 for(h=1,#controls2,
   my(row=controls2[h],p=row[1],q=row[2],v=9*p,w=q,g=gcd(v,w),z=(v-w*theta2)/g,found=List());
   for(i=1,16,for(j=1,32,my(rhs=z/(allratC[j]*reps2[i]),rr=nfroots(nf2,varC^2-rhs));
     if(#rr,if(rr[1]^2!=rhs,error("incorrect algebraic square root"));listput(found,[i-1,allratC[j]]))));
   if(#found!=1,error("ambiguous control class ",row,found));
   print("CONTROL ",[p,q,found[1][1],found[1][2]]));
}
