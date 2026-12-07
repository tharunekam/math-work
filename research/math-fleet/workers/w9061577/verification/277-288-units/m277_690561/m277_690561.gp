default(parisizemax,1800000000);
default(parisize,64000000);
read("unit-ideal-certificates.gp");
F=Polrev([-3026972, -1435200, -3739716, -775296, 293121]);print("FORM ",F);w77CertUnit(F);
quit
