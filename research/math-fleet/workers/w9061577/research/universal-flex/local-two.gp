default(parisizemax,1024000000);
n=210768;e=ellinit([0,-1,0,0,n^2]);p=[0,n];
print("local_original=",elllocalred(e,2));em=ellminimalmodel(e,&tr);pm=ellchangepoint(p,tr);
print("minimal=",em[1..5]," change=",tr," point=",pm," oncurve=",ellisoncurve(em,pm));
print("local_minimal=",elllocalred(em,2)," saturation2=",ellsaturation(em,[pm],2));
for(k=1,8,q=ellmul(em,pm,k);print(k," v2=",valuation(q[1],2),",",valuation(q[2],2)));
quit
