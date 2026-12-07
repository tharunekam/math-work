default(parisizemax,1024000000);
default(parisize,100000000);
u=eval(getenv("W77U"));v=eval(getenv("W77V"));a=u^3+v^3;b=u+v;
E=ellinit(ellfromeqn(a*x^3-y^3-b*x+y-210768));
T=elltors(E);R=ellrank(E,0);
print([u,v,E[1..5],E.disc,T[1],T[3],R[1],R[2],R[4]]);
quit
