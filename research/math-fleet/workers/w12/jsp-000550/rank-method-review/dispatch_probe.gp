\\ Load norm43_field.gp and norm43_elliptic.gp before this input.
H=varhigher("dispatch",x);
ff=nffactor(bn,H^3+E43.a2*H^2+E43.a4*H+E43.a6);
ds=vector(matsize(ff)[1],i,poldegree(ff[i,1]));
if(ds!=[3],error("unexpected two-division degrees"));
print("two-division factor degrees ",ds);
