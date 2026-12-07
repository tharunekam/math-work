default(parisizemax,1000000000);
u=1;v=11;n=210768;a=u^3+v^3;b=u+v;e=ellinit([0,0,9*a*n,-3*a*b,a^2+a*b^3-27*a^2*n^2]);c=ell2cover(e);print(vector(#c,i,c[i][1]));
quit
