default(parisizemax,1000000000);
n=210768;
for(i=1,2,u=if(i==1,1,23);v=if(i==1,3,41);a=u^3+v^3;b=u+v;e=ellinit([0,0,9*a*n,-3*a*b,a^2+a*b^3-27*a^2*n^2]);p=if(i==1,[307672,143413164],[28212061180381037914708561595015972/167682394722730199452862401,4570647193222607178478154036640499860085808441535704/2171356841694543330750033799939615453601]);print("u,v=",u,",",v," oncurve=",ellisoncurve(e,p)," conductor=",ellglobalred(e)[1]," rootno=",ellrootno(e));print("rank=",ellrank(e,0,[p]));print("saturation=",ellsaturation(e,[p],5)));
quit
