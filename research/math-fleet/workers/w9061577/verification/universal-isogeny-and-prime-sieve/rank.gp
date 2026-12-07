default(parisizemax,1100000000);
default(parisize,64000000);
n=210768;f=x*y^2+96*y-3*n^2*x^3-72*n^2*x^2+768;
model=ellfromeqn(f);e=ellinit(model);em=ellminimalmodel(e,&tr);
print("plane=",f," input=",model," minimal=",em[1..5]," change=",tr);
print("discriminant=",em.disc," conductor=",ellglobalred(em)[1]," local2=",elllocalred(em,2)," torsion=",elltors(em));
print("rank=",ellrank(em,0));
quit
