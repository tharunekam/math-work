ts=[4,47,9932,100831,20997716,213158159,44389163164,450616248767];
for(i=1,#ts,t=ts[i];b=12*t+7;c=12*t^2+19*t+8;A=b*c;E=ellinit([0,A+b+c,0,A*(1+b+c),A*A]);w=ellisomat(E,,1);for(j=1,#w[1],v=w[1][j];F=factor(x^3+v[1]*x+v[2]);r=List();for(k=1,matsize(F)[1],if(poldegree(F[k,1])==1,listput(r,-polcoef(F[k,1],0)/polcoef(F[k,1],1))));print(t," ",j," ",w[2][1,j]," ",v[1]," ",v[2]," ",#r," ",Vec(r)));)
