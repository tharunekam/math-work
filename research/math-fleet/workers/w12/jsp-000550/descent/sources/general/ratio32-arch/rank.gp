fieldNext(2,3);f32=36*x^6+96*x^5-300*x^3+96*x+81;
if(polyNext!=288^2*subst(f32,x,x/12),error("incorrect monic model"));
if(dimNext!=5||sNext!=[2,3,5,20789],error("global Kummer data"));
rr32=vector(2^#ratNext,j,prod(i=1,#ratNext,if(bittest(j-1,i-1),ratNext[i],1)));
sq32=varhigher("sq32",x);t32=[-1,1,-2,2];y32=[15,3,39,57];m32=[6,11,10,14];
{
for(k=1,4,if(y32[k]^2!=subst(f32,x,t32[k]),error("rational control"));my(u=(12*t32[k]-thetaNext)/repsNext[m32[k]+1],ok=0);
for(i=1,#rr32,my(w=nfroots(bnNext,sq32^2-u/rr32[i]));if(#w,if(w[1]^2*rr32[i]!=u,error("global square"));ok=1;break));
if(!ok,error("control mask")));print("GLOBAL MASKS ",m32);
}
ps32=idealprimedec(bnNext,3);if(vector(#ps32,i,ps32[i][3]*ps32[i][4])!=[2,1,1,2],error("unexpected local field"));
ct32=apply(ctxNext,ps32);bit32(z)=sum(j=1,#ct32,4^(j-1)*signNext(z,ct32[j]));
span32(xs)=Set(vector(2^#xs,m,my(b=0);for(i=1,#xs,if(bittest(m-1,i-1),b=bitxor(b,xs[i])));b));
A32=span32([bit32(3),bit32(-1)]);B32=span32([bit32(3),bit32(-1),bit32(-30-thetaNext),bit32(-24-thetaNext)]);
for(i=1,2,if(!issquare(subst(polyNext,x,[-30,-24][i])+O(3^70)),error("missing 3-adic points")));
actual32=select(i->setsearch(B32,bit32(repsNext[i+1])),[0..31]);if(#B32!=4*#A32||actual32!=[0..15]||span32(m32)!=actual32,error("local global rank contradiction"));print("LOCAL MASKS ",[actual32,#A32,#B32]);
