default(parisizemax,1800000000);
default(parisize,64000000);
read("unit-ideal-certificates.gp");
F=Polrev([-3983, 3456, -7326, 1152, 873]);print("FORM ",F);w77CertUnit(F);
quit
