default(parisizemax,1800000000);
default(parisize,64000000);
read("unit-ideal-certificates.gp");
F=Polrev([2684737, 61550104, 8399220, 382576, 2980]);print("FORM ",F);w77CertUnit(F);
quit
