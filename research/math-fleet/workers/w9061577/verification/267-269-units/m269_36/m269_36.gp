default(parisizemax,1800000000);
default(parisize,64000000);
read("unit-ideal-certificates.gp");
F=Polrev([-55144223, -1350828, -2435022, -368244, 6705]);print("FORM ",F);w77CertUnit(F);
quit
