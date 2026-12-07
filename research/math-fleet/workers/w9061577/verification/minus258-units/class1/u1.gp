default(parisizemax,1800000000);
default(parisize,64000000);
read("unit-ideal-certificates.gp");
F=Polrev([-145847, -5996, 43884, -36224, 728]);print("FORM ",F);w77CertUnit(F);
quit
