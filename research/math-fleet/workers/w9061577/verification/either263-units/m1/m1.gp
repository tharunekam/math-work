default(parisizemax,1800000000);
default(parisize,64000000);
read("unit-ideal-certificates.gp");
F=Polrev([-3685532, 867472, -2117460, 1589848, 7825]);print("FORM ",F);w77CertUnit(F);
quit
