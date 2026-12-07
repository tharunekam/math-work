default(parisizemax,1800000000);
default(parisize,64000000);
read("unit-ideal-certificates.gp");
F=Polrev([-99079, 43896, 43422, 35832, -2383]);print("FORM ",F);w77CertUnit(F);
quit
