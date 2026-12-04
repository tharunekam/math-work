v=x^3;l=x*(2-v)/(v+1);h=v/(v-1)^2;
if(-(l^3-1)/(v-1)!=((v-1)/(v+1))^3*(1-h+7*h^2),error("doubling identity"));
print("doubled Fermat identity exact");
F=x^3-21*x-7-y^3;E=ellinit(ellfromeqn(F));S=ellminimalmodel(E);
print("Jacobian minimal model ",S[1..5],"; rank ",ellrank(S));
quit;
