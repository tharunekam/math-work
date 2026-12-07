default(parisizemax,1800000000);
default(parisize,64000000);
read("unit-ideal-certificates.gp");
F=Polrev([-1826063, 602920, -159978, -257432, 22417]);print("FORM ",F);w77CertUnit(F);
quit
