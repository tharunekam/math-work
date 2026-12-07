default(parisizemax,1800000000);
default(parisize,64000000);
read("unit-ideal-certificates.gp");read("hensel-unit-residues.gp");w77EvaluateControl();
F=Polrev([27441, 11458908, 110178, -1692, -212975]);print("FORM ",F);w77CertUnit(F);
quit
