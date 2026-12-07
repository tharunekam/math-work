default(parisizemax,1800000000);
default(parisize,64000000);
read("unit-ideal-certificates.gp");
F=Polrev([-3910607, 289652, 2150250, 1685084, 67321]);print("FORM ",F);w77CertUnit(F);
quit
