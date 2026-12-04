{lines=readstr("small_height.log");tested=0;tor=0;remain=0;mk=0;for(i=1,#lines,my(v=eval(Str("[",strjoin(strsplit(lines[i]," "),","),"]")),m=v[1],a=v[2],b=v[3],z=v[4],u=if(m%9,2,6),M=if(m%9,m,m/9),W=m^8*2^21*3^26*7^3,E=ellinit([0,0,0,0,-432*m^2]),G=[u^2*a/b^2,u^3*z/(2*b^3)],k=1,T=G);
if(!ellisoncurve(E,G),error("bad point"));if(ellmul(E,G,6)==[0],tor++;next);tested++;
while(k<=128,my(ak=numerator(T[1]/u^2));if(ak^429>W^(k*k)*M^572*3^1287,break);k*=2;T=elladd(E,T,T));
mk=max(mk,k);if(k>128,remain++;print("small actual ",[m,a,b,z])));print("candidate x coordinates ",#lines," torsion ",tor," nontorsion ",tested," max multiplier ",mk," unresolved ",remain);}
quit;
