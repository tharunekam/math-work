L=[37734,169233,293266];U=[188670,225777,317098];d0=124;
print("source ",ellrank(ellinit([0,0,0,0,-432*d0^2])));
{for(i=1,3,for(j=i+1,3,my(D=L[j]^3-L[i]^3,F=factor(D),c=prod(k=1,matsize(F)[1],F[k,1]^(F[k,2]\3)),d=D/c^3,E=ellinit([0,0,0,0,-432*d^2]));print("pair ",i," ",j," c ",c," d ",d," rank ",ellrank(E));));}
quit;
