default(parisizemax,1100000000);
default(parisize,64000000);
m=ellinit([0,0,0,0,13173^2]);g1=[78,13191];g2=[2581635/5041,6279741978/357911];t=[0,13173];
print("points=",vector(3,i,ellisoncurve(m,[g1,g2,t][i]))," torsion order=",ellorder(m,t)," disc=",m.disc);
for(i=1,3,b=[3,5,7][i];print("prime_bound=",b," saturation=",ellsaturation(m,[g1,g2],b)));
for(i=1,2,p=[23,71][i]; ep=ellinit(m[1..5],p);print("p=",p," structure=",ellgroup(ep)," cardinal=",ellcard(ep)," root_minus3=",kronecker(-3,p)));
quit
