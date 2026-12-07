default(parisizemax,1024000000);
default(parisize,64000000);
n=210768;
e=ellinit([0,-1,0,0,n^2]);
p=[0,n];
print("model=",e[1..5]," discriminant=",e.disc," seed_on_curve=",ellisoncurve(e,p));
print("torsion=",elltors(e)," conductor=",ellglobalred(e)[1]," root_number=",ellrootno(e));
print("rank=",ellrank(e,0,[p]));print("saturation_seed=",ellsaturation(e,[p],5));
quit
