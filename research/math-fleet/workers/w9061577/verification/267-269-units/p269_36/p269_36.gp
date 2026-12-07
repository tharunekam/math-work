default(parisizemax,1800000000);
default(parisize,64000000);
read("unit-ideal-certificates.gp");
F=Polrev([-3164828, -210144, -2642508, -1342512, 161577]);print("FORM ",F);w77CertUnit(F);
quit
