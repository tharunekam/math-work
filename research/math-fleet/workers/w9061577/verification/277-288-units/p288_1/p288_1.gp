default(parisizemax,1800000000);
default(parisize,64000000);
read("unit-ideal-certificates.gp");
F=Polrev([-32324, -2744, -5592, 772, 97]);print("FORM ",F);w77CertUnit(F);
quit
