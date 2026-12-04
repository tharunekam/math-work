bf=bnfinit(pairpoly,1);
E0=ellinit(vector(5,i,qtwo[2][5][i]),bf);
Emin=ellminimalmodel(E0,&Umin);
if(#Emin<10,error("minimal model failure"));
if(ellchangecurve(E0,Umin)[1..5]!=Emin[1..5],error("transform invalid"));
if(!Emin.disc,error("minimal singular"));
if(vecmax(vector(5,i,denominator(nfalgtobasis(bf,Emin[i]))))!=1,error("nonintegral"));
enc(v)={my(vv=Vecrev(lift(v)),dd=denominator(vv));return([dd,vv*dd]);}
print("MIN COEFFICIENT DIGITS ",vector(5,i,#Str(vecmax(abs(nfalgtobasis(bf,Emin[i]))))));
print("MIN CHANGE ",vector(4,i,enc(Umin[i])));
print("MIN NORMDISCR ",factor(abs(nfeltnorm(bf,Emin.disc))));
print("MIN COEFFS ",vector(5,i,enc(Emin[i])));
print("MIN CERTIFIED ",[Emin.j==E0.j,Emin.disc*Umin[1]^12==E0.disc]);
