default(parisizemax,1800000000);
default(parisize,64000000);
read("unit-ideal-certificates.gp");
F=Polrev([240136, -1502032, -46812, 55412, -87407]);print("FORM ",F);w77CertUnit(F);
quit
