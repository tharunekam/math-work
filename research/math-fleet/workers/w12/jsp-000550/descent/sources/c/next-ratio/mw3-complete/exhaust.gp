{
my(npoints=0,nhits=0);mdDy=2^14; mkDy(5);tbDy=tableDy(5);
for(i=1,#cellNext,my(t0=cellNext[i][1],z0=cellNext[i][2],h=valuation(2*z0,2),found=0);
 if(h>=14,error("undetermined dyadic sign"));
 for(a=0,2^h-1,my(tt=t0+mdDy*(a+7*2^h),val=subst(dOrig,x,tt));if((val-z0^2)%(mdDy*2^h),next);
 my(t=tt+O(2^precDy),z=sqrt(subst(dOrig,x,t)));if(valuation(z-z0,2)<14,z=-z);if(valuation(z-z0,2)<14,error("Hensel mismatch"));found=1;
 my(ret=testFullDy(t,z,5,tbDy));npoints++;if(#ret,print("SURVIVED ",[t0,z0,ret]);nhits+=#ret);break);
 if(!found,next));
print("EXHAUST ",[#cellNext,npoints,8*npoints,nhits]);
if(nhits,error("surviving collision residue"));
}
