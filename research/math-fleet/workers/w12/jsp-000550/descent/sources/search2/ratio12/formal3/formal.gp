initEven(5);
bitF=350;mdF=3^nF;
liftN(A)=vector(2,j,A[j]*(1+O(3^bitF)));
ptN(t,z)={my(s=1/(t-5));return([s,s^3*z]);}
{
my(a=3^7+O(3^bitF),b=3^(-7)+O(3^bitF),w=sqrt(subst(dOrig,x,a)),v=sqrt(subst(dOrig,x,b)),P=ptN(a,w),Q=ptN(b,v));
refN=pairEven(P[1],P[2],Q[1],Q[2],0);
}
normKeyN(A)={my(t=pedEven(A));if(vecmin(apply(z->padicprec(z,3),t))<nF,error("low precision"));
 if(vecmin(apply(z->valuation(z,3),t))<0,error("outside reference chart"));
 return(apply(z->lift(Mod(z,mdF)),t));
}
keyOfN(A)=normKeyN(sumEven(A,refN));
pointsN=[[-1,39],[1,33],[-2,12],[2,60],[-1/2,285/8]];
genN=vector(6,i,multEven(liftN(if(i<=5,knownEven(pointsN[i][1],pointsN[i][2]),infEven())),4));
repsN=[0];keysN=Map();mapput(keysN,normKeyN(refN),0);
addGenN(Q)={
 my(d=0,r=-1,q0=0,ts=List(),old=repsN);
 for(k=1,3^(nF-1),my(R=multEven(Q,k),key=keyOfN(R));if(mapisdefined(keysN,key,&q0),d=k;r=q0;break);listput(ts,R));
 if(!d,error("order too high"));
 for(k=1,d-1,for(j=1,#old,my(T=if(j==1,ts[k],sumEven(ts[k],old[j])),key=keyOfN(T));
   if(mapisdefined(keysN,key),error("unexpected collision"));
   mapput(keysN,key,#repsN);repsN=concat(repsN,[T])));
 return([d,r]);
}
relationsN=vector(6,i,addGenN(genN[i]));
print("GROUP ",[nF,relationsN,#repsN,vector(6,i,mapget(keysN,keyOfN(genN[i])))]);
revN=Polrev(Vec(dOrig))/3;
{
for(i=1,#inputF,my(t0=inputF[i][1],w0=inputF[i][2],w=w0+mdF*7+O(3^bitF),t=t0+O(3^bitF),ans=-1);
 for(j=1,12,t-=(subst(revN,x,t)-w^2/3)/subst(deriv(revN),x,t));
 if(valuation(subst(revN,x,t)-w^2/3,3)<100,error("Hensel"));
 if(valuation(t-t0,3)<nF,error("bad local disk"));
 my(P=knownEven(1/t,w/t^3),T=multEven(P,4),key=keyOfN(T));
 if(!mapisdefined(keysN,key,&ans),ans=-1);
 print("CELL ",[t0,w0,ans]));
}
