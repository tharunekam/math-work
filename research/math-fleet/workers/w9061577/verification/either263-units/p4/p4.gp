default(parisizemax,1800000000);
default(parisize,64000000);
read("unit-ideal-certificates.gp");
F=Polrev([-44063, -1012688, -143940, -1570784, -8986268]);print("FORM ",F);w77CertUnit(F);
quit
