default(parisizemax,1800000000);
default(parisize,64000000);
read("unit-ideal-certificates.gp");read("hensel-unit-residues.gp");w77EvaluateControl();
F=Polrev([-66263, -141664, 121524, -161728, -67868]);print("FORM ",F);w77CertUnit(F);
quit
