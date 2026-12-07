default(parisizemax,1800000000);
default(parisize,64000000);
read("unit-ideal-certificates.gp");read("hensel-unit-residues.gp");w77EvaluateControl();
F=Polrev([-126135, 346104, 60876, 51984, -33212]);print("FORM ",F);w77CertUnit(F);
quit
