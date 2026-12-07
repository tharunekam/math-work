default(parisizemax,1800000000);
default(parisize,64000000);
read("unit-ideal-certificates.gp");
F=Polrev([-318143, -655224, 1758, -792, -407]);print("FORM ",F);w77CertUnit(F);
quit
