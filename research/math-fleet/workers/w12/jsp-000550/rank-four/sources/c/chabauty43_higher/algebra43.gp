rationalpoly43(z)={my(f=lift(z),d=lcm(vector(6,j,denominator(polcoef(f,j-1)))));return([d,vector(6,j,polcoef(d*f,j-1))]);}
{
my(data=concat([theta43,d0*barh0,E43.a2,E43.a4,E43.a6],concat(vector(#rankpts43,i,rankpts43[i]))));
print("ALGEBRA ",vector(#data,i,rationalpoly43(data[i])));
}
