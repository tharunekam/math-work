default(parisizemax,1800000000);
default(parisize,64000000);
read("unit-ideal-certificates.gp");
read("hensel-unit-residues.gp");w77EvaluateControl();
F=Polrev([-44063, -1012688, -143940, -1570784, -8986268]);print("FORM ",F);w77CertUnit(F);
quit
