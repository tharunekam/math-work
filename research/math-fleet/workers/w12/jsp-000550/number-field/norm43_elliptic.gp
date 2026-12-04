\\ Load norm43_field.gp. Curve for the one admitted global class.
d0=ab2(486,17);
barh0=theta43^3+(32-20*si)*theta43^2+(-1512+216*si)*theta43+(-2916+11664*si);
barh1=3*theta43^2+2*(32-20*si)*theta43-1512+216*si;
barh2=3*theta43+32-20*si;
E43=ellinit([0,d0*barh1,0,d0^2*barh0*barh2,d0^3*barh0^2],bn);
print("j degree ",poldegree(minpoly(E43.j))," j minpoly ",minpoly(E43.j));
print("j ",E43.j);
zz=varhigher("sq43",x);
for(i=1,2,my(t0=[18/17,6][i],u0=27*t0,f43=ab4(u0,1)/d0,ww=nfroots(bn,zz^2-f43));if(#ww!=2,error("missing elliptic control"));my(pt=[d0*barh0/(u0-theta43),d0^2*barh0*ww[1]/(u0-theta43)^2]);if(!ellisoncurve(E43,pt),error("map failed"));print("CONTROL ",t0," on E, x=",pt[1]));
