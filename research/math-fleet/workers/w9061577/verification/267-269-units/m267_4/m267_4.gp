default(parisizemax,1800000000);
default(parisize,64000000);
read("unit-ideal-certificates.gp");
F=Polrev([134657, 253472, -250980, -79744, -76508]);print("FORM ",F);w77CertUnit(F);
quit
