v=x^3; l=x*(2-v)/(1+v); h=v/(v-1)^2;
if(-(l^3-1)/(v-1)!=((v-1)/(v+1))^3*(1-h+7*h^2),error("doubling reduction"));
z=x+7/x;if(z^3-21*z-7!=(x^6-7*x^3+343)/x^3,error("quotient equation"));
print("verified both rational identities");
F=y^3-x^3+21*x+7;
a=ellfromeqn(F);E=ellinit(a);Em=ellminimalmodel(E);
print("plane cubic y^3=x^3-21x-7; original ",a," minimal ",vector(5,i,Em[i])," rank ",ellrank(Em)," torsion ",elltors(Em));
quit;
