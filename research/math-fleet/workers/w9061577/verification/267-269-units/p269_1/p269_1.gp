default(parisizemax,1800000000);
default(parisize,64000000);
read("unit-ideal-certificates.gp");
F=Polrev([-7120863, -315216, -2642508, -895008, 71812]);print("FORM ",F);w77CertUnit(F);
quit
