default(parisizemax,1100000000);
default(parisize,64000000);
m=ellinit([0,0,0,0,13173^2]);mm=ellminimalmodel(m,&tr);
print("model=",m[1..5]," minimal=",mm[1..5]," change=",tr," torsion=",elltors(m)," conductor=",ellglobalred(m)[1]," local2=",elllocalred(m,2));
print("rank=",ellrank(m,0));
quit
