dOrig=9*x^6+192*x^5-600*x^3+192*x+1296;
neutralG=[1,0];
extendG(P,lim)={
 my(R=P,j=1,id,K=#vecG);
 while(!mapisdefined(mapG,R,&id),R=rawEven(R,P);j++;if(j>lim,error("bad finite class order")));
 listput(byG,j);listput(relG,id);
 my(U=vector(K*j,k,if(k<=K,vecG[k],0)));R=neutralG;
 for(m=1,j-1,R=rawEven(R,P);for(k=1,K,my(Q=rawEven(vecG[k],R));U[m*K+k]=Q;mapput(mapG,Q,m*K+k-1)));
 vecG=U;
}
pointG(t,z,p)={if(t==p,if(z==3,return(neutralG),return(infEven())));return(knownEven(Mod(t,p),Mod(z,p)));}
goodG(p,bound)={
 pG=p;dOrig=Mod(1,p)*(9*x^6+192*x^5-600*x^3+192*x+1296);
 my(n=subst(hyperellcharpoly(dOrig),x,1),fac=Vec(factor(bound)[,1]),div=n);
 for(i=1,#fac,div/=fac[i]^valuation(n,fac[i]));my(target=n/div);
 if(target*9<p||target>70000,return(0));
 my(c=0);while(c<p&&issquare(subst(dOrig,x,Mod(c,p))),c++);if(c==p,return(0));initEven(Mod(c,p));
 my(ts=[-1,1,-2,2,-1/2],zs=[39,33,12,60,285/8],seeds=concat(vector(5,i,knownEven(Mod(ts[i],p),Mod(zs[i],p))),[infEven()]));
 mapG=Map();mapput(mapG,neutralG,0);vecG=[neutralG];byG=List();relG=List();
 for(i=1,6,extendG(rawMult(seeds[i],div),target));
 if(#vecG<target,for(t=0,p-1,my(dd=subst(dOrig,x,Mod(t,p)));if(!issquare(dd),next);my(P=rawMult(knownEven(Mod(t,p),sqrt(dd)),div));if(!mapisdefined(mapG,P),extendG(P,target));if(#vecG==target,break)));
 if(#vecG!=target,print("INCOMPLETE ",[p,bound,#vecG,target]);return(0));
 my(fib=vector(p,i,List()),loc=Set([[p,3],[p,p-3],[12%p,(-5*(12^3-12))%p]]),cand=List());for(y0=0,p-1,listput(fib[1+(y0*(y0^2-1)*(y0^2-4))%p],y0));
 for(x0=1,p-1,my(ys=fib[1+(12*x0*(x0^2-1)*(x0^2-4))%p]);for(i=1,#ys,my(t=ys[i]/Mod(x0,p),z=2*(t^5-12)*x0^2-5*(t^3-12));loc=setunion(loc,[[lift(t),lift(z)]])));
 for(i=1,#loc,my(P=rawMult(pointG(loc[i][1],loc[i][2],p),div),idx);if(!mapisdefined(mapG,P,&idx),error("candidate absent from group"));listput(cand,idx));
 print("GOOD ",[p,bound,n,div,Vec(byG),Vec(relG),#loc,Set(Vec(cand))]);return(1);
}
