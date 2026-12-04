\\ Independent Hermite/CRT cubic interpolation for the even-sextic two-point chart.
\\ Data are [U,V] with U monic quadratic and linear V; the divisor is D-U_infinity.
D2=9*x^6+48*x^5-150*x^3+48*x+81;
F2=simplify(x^6*subst(D2,x,5+1/x));
H2=simplify(x^3*((5+1/x)^3+1));
pb=600;
cl(v,n)=Col(vector(n,j,polcoef(v,j-1)));
remainderQ(v,U,n,k)={
 my(a=vector(k,j,0),b=vector(k,j,polcoef(U,j-1)),last);
 forstep(i=n,0,-1,last=a[k];a=vector(k,j,if(j==1,polcoef(v,i),a[j-1])-last*b[j]));
 return(Polrev(a));
}
fixedReduce(W,V)={
 my(h=V^2-F2,l=polcoef(h,6),m=polcoef(h,5)-l*polcoef(W,3));
 my(n=polcoef(h,4)-l*polcoef(W,2)-m*polcoef(W,3),u=x^2+(m/l)*x+n/l);
 return([u,-remainderQ(V,u,3,2)]);
}
addH(A,B)={
 my(M=matrix(4,4),v=concat(cl(A[2],2),cl(B[2],2)));
 for(j=1,4,M[,j]=concat(cl(remainderQ(x^(j-1),A[1],3,2),2),cl(remainderQ(x^(j-1),B[1],3,2),2)));
 my(V=Polrev(matsolve(M,v)));
 return(fixedReduce(A[1]*B[1],V));
}
doubleH(A)={
 my(W=A[1]^2,M=matrix(4,4),V=A[2],rhs=cl(remainderQ(F2+V^2,W,6,4),4));
 for(j=1,4,M[,j]=cl(remainderQ(2*V*x^(j-1),W,4,4),4));
 return(fixedReduce(W,Polrev(matsolve(M,rhs))));
}
negH(A)=[A[1],-A[2]];
timesH(A,n)={
 if(n<=0,error("nonpositive multiple"));
 if(n==1,return(A));
 my(q=timesH(A,n\2),r=doubleH(q));if(n%2,r=addH(r,A));return(r);
}
pointH(t,z)={my(s=1/(t-5));return([s,s^3*z]);}
pairH(P,Q,same)={
 my(xp=P[1],yp=P[2],xq=Q[1],yq=Q[2]);
 my(m=if(same,subst(deriv(F2),x,xp)/(2*yp),(yq-yp)/(xq-xp)));
 return([(x-xp)*(x-xq),yp+(x-xp)*m]);
}
liftH(A)=vector(2,j,A[j]*(1+O(2^pb)));
imageH(t,z)=pairH(pointH(t,z),[0,-3],0);
keyH(A)={
 my(v=remainderQ(A[2]-H2,A[1],3,2)/2);
 my(coords=[polcoef(A[1],1),polcoef(A[1],0),polcoef(v,1),polcoef(v,0)]);
 for(i=1,4,if(padicprec(coords[i],2)<5,error("insufficient key precision")));
 if(vecmin(apply(c->valuation(c,2),coords))<0,return([]));
 return(vector(4,i,lift(Mod(coords[i],32))));
}
refH=pairH(pointH(0,9),[0,3],0);
diffH=pairH(pointH(1,6),pointH(-2,-15),0);
inftyH=pairH([0,-3],[0,-3],1);
offsetH(s,j)={
 my(A=if(s==1,diffH,negH(diffH)));
 if(j!=0,A=addH(A,if(j<0,negH(inftyH),timesH(inftyH,j))));
 return(liftH(addH(refH,negH(timesH(A,27)))));
}
offsetsH=vector(8,j,offsetH(if(j<=4,1,-1),[0,1,2,-1][1+(j-1)%4]));
genH(t)={my(v=t+O(2^pb));return(imageH(v,sqrt(subst(D2,x,v))));}
tableH()={
 my(g=apply(genH,[-1/3,2/3,-2/3]),base=vector(3,i,timesH(g[i],108)),tb=Map());
 my(tab=vector(3,i,vector(7,k,timesH(base[i],k))));
 for(a=0,7,for(b=0,7,for(c=0,7,my(v=[a,b,c],A=liftH(refH));
   for(j=1,3,if(v[j],A=addH(A,tab[j][v[j]])));
   my(key=keyH(A));if(#key!=4,error("nonintegral table point"));mapput(tb,key,1))));
 print("TABLE ",Vec(tb));return(tb);
}
checkH(tb,t0,z0,n)={
 my(mod=2^n,h=valuation(2*z0,2));
 if(h>=n,error("ambiguous zero residue"));
 for(a=0,2^h-1,my(v=t0+mod*(a+13*2^h),rhs=subst(D2,x,v));
   if((rhs-z0^2)%(mod*2^h),next);
   my(t=v+O(2^pb),z=sqrt(subst(D2,x,t)));
   if(valuation(z-z0,2)<n,z=-z);
   if(valuation(z-z0,2)<n,error("wrong square-root sheet"));
   my(P=timesH(imageH(t,z),27),keys=vector(8,j,keyH(addH(P,offsetsH[j]))));
   return([1,sum(j=1,#keys,mapisdefined(tb,keys[j])),sum(j=1,8,#keys[j]==0)]));
 return([0,0,0]);
}
runH()={
 my(tb=tableH(),sm=[0,0,0]);
 for(i=1,#cellsH,sm+=checkH(tb,cellsH[i][1],cellsH[i][2],14));
 print("EXHAUST ",[#cellsH,sm]);
}
runH();
