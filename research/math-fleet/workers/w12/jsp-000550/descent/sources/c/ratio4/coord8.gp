{
my(modu=512,ncell=0,seen=List());
for(i=1,#cellsD,my(t0=cellsD[i][1],z0=cellsD[i][2],j=valuation(2*z0,2),found=0);for(a=0,2^j-1,my(tt=t0+modu*(a+7*2^j),dd=subst(dOrig,x,tt));if((dd-z0^2)%(modu*2^j),next);
 my(t=tt+O(2^pcD),z=sqrt(subst(dOrig,x,t)));if(valuation(z-z0,2)<9,z=-z);if(valuation(z-z0,2)<9,error("wrong cell"));
 my(P=multEven(knownEven(t,z),9),co=coord8(P));listput(seen,co);print("COORD8 ",[t0,z0,co]);ncell++;found=1;break);if(!found,print("IMPOSSIBLE ",[t0,z0])));
print("CURVE8 ",[#cellsD,ncell,Set(Vec(seen))]);
}
