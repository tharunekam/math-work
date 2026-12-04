if(type(precDy)!="t_INT",precDy=800);
mdDy=2^14;
embedDy(A)=[A[1]*(1+O(2^precDy)),A[2]*(1+O(2^precDy))];
mkDy(c)={
 initEven(c);my(s=-1/c);refDy=pairEven(s,9*s^3,0,3,0);hhDy=simplify(x^3*((c+1/x)^3+1));
 my(diff=rawEven(knownEven(1,6),negEven(knownEven(-2,15))),I=infEven());corrDy=vector(8);
 for(i=1,8,my(sg=if(i<=4,1,-1),j=[0,1,2,-1][1+(i-1)%4],Q=if(sg==1,diff,negEven(diff)),R=if(j==0,Q,rawEven(Q,if(j>0,rawMult(I,j),negEven(I)))));
 corrDy[i]=embedDy(rawEven(refDy,negEven(rawMult(R,27)))));
 refLocDy=coordsDy(refDy);
}
coordsDy(P)={my(U=P[1],V=rmodEven(P[2]-hhDy,U)/2);return([polcoef(U,1),polcoef(U,0),polcoef(V,1),polcoef(V,0)]);}
locGenDy(i)={my(t=[-1,2,-2][i]/3+O(2^precDy),w=sqrt(subst(dOrig,x,t)));return(knownEven(t,w));}
liftKeyDy(V,n)={my(xc=coordsDy(V));if(vecmin(vector(4,j,padicprec(xc[j],2)))<n,error("low key precision"));if(vecmin(vector(4,j,valuation(xc[j],2)))<0,return([]));return(vector(4,j,lift(Mod(xc[j],2^n))));}
powListDy(P,a,n)={my(V=vector(n));for(i=1,n,V[i]=multEven(P,a*i));return(V);}
tableDy(n)={my(k=2^(n-2),gs=vector(3,i,powListDy(locGenDy(i),108,k-1)),hits=Map(),U=embedDy(refDy));for(a=0,k-1,for(b=0,k-1,for(c=0,k-1,my(ids=[a,b,c],T=U);for(i=1,3,if(ids[i],T=sumEven(T,gs[i][ids[i]])));my(key=liftKeyDy(T,n));if(#key!=4,error("formal element outside reference chart"));mapput(hits,key,1))));print("TABLE ",[n,k,k^3,#hits,Vec(hits)]);return(hits);}
testFullDy(t,z,n,map)={my(P=multEven(knownEven(t,z),27),ret=List());for(i=1,8,my(lev=liftKeyDy(sumEven(P,corrDy[i]),n));if(mapisdefined(map,lev),listput(ret,i)));return(Vec(ret));}
