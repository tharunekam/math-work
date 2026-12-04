{foreach([19,43,73,193,331,439,853,1873,3529,5167],p,my(c=znprimroot(p));for(i=0,2,my(d=c^i,E=ellinit([0,0,0,0,-432*d^2],p),g=ellgroup(E));print("prime ",p," class ",i," group ",g," admissible large indices ",select(z->z>12,divisors(g[1]/3)))));}
quit;
