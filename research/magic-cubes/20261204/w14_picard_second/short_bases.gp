s=readstr("opposite.gp");for(i=1,6,eval(s[i]));
E=ellinit([0,0,0,0,-432*d^2]);A=p;B=q;
Ind=[[-3,-2],[-2,-3],[0,1],[0,2],[1,-1],[1,0],[1,1]];
S=vector(#Ind,i,row(elladd(E,ellmul(E,A,Ind[i][1]),ellmul(E,B,Ind[i][2]))));
height(z)=max(poldegree(numerator(z)),poldegree(denominator(z)));
{for(i=1,#Ind,for(j=i+1,#Ind,my(D=S[i][1]^3-S[j][1]^3,EC=ellinit([0,0,0,0,-432*D^2]),P=W(S[i][1],S[j][1],D),Q=W(S[i][2],S[j][2],D),R=elladd(EC,P,Q),h=apply(z->height(z[2]/(36*D)),[P,Q,R]),H=[2*h[1],h[3]-h[1]-h[2];h[3]-h[1]-h[2],2*h[2]],det=matdet(H),fac=factor(det));
print("GR ",i," ",j," ",h," twice Gram ",H," determinant ",det);
for(k=1,matsize(fac)[1],if(fac[k,2]<2,next);my(ell=fac[k,1],lines=concat([[0,1]],vector(ell,h,[1,h-1])),pending=select(r->((r*H*r~)/2)%ell^2==0,lines));forprime(p=5,1001,if(p==ell||!#pending,next);for(t0=0,min(25,p-1),my(a,b,g,V,Z);
iferr(a=Mod(1,p)*subst(S[i],t,t0);b=Mod(1,p)*subst(S[j],t,t0);g=a[1]^3-b[1]^3;if(!g,next);V=W(a[1],b[1],g);Z=W(a[2],b[2],g),ex,next);
my(C=ellinit([0,0,0,0,-432*g^2],p),order=ellgroup(C)[1]);if(order%ell,next);
my(before=pending);pending=select(r->ellmul(C,elladd(C,ellmul(C,V,r[1]),ellmul(C,Z,r[2])),order/ell)==[0],before);if(#pending<#before,print("local ",i," ",j," ell ",ell," t,p ",[t0,p]," excluded ",setminus(Set(before),Set(pending))));
if(!#pending,break));if(!#pending,break));if(#pending,print("UNRESOLVED ",i," ",j," ",ell," ",pending)));));}
quit;
