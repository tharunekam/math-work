A=[1183805013,1183924203,1183924204];
for(i=1,2,for(j=i+1,3,D=A[i]*A[j]; fd=quaddisc(D);print("pair ",i," ",j," raw ",D," fundamental_disc ",fd," conductor ",sqrtint(4*D/fd)," fieldreg ",quadregulator(fd)," orderreg ",quadregulator(4*D)," norm_unit_field ",quadunitnorm(fd)," norm_unit_order ",quadunitnorm(4*D));))
for(i=1,2,for(j=i+1,3,D=A[i]*A[j]; u=quadunit(4*D); print("unit ",i," ",j," x=",component(u,2)," y=",component(u,3)," disc=",4*D);))
