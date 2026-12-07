default(parisize,100000000);
default(parisizemax,1000000000);
u=eval(getenv("W77U"));v=eval(getenv("W77V"));a=u^3+v^3;b=u+v;
F=a*x^3-y^3-b*x+y-210768;
eq=ellfromeqn(F);E=ellinit(eq);print("uv=",[u,v]," coeffs=",eq," disc=",E.disc);
print("torsion=",elltors(E)[1]);R=ellrank(E,0);print("rank_bounds=",R[1..2]);quit
