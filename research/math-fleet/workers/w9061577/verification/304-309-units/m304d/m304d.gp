default(parisizemax,1800000000);
default(parisize,64000000);
read("unit-ideal-certificates.gp");read("hensel-unit-residues.gp");w77EvaluateControl();
F=Polrev([-1518044, 5014992, 90252, 792, -207]);print("FORM ",F);w77CertUnit(F);
quit
