default(parisizemax,1800000000);
default(parisize,64000000);
read("unit-ideal-certificates.gp");read("hensel-unit-residues.gp");w77EvaluateControl();
F=Polrev([-56060, 230736, 60876, 77976, -74727]);print("FORM ",F);w77CertUnit(F);
quit
