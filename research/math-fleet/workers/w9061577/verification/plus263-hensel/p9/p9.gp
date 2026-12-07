default(parisizemax,1800000000);
default(parisize,64000000);
read("unit-ideal-certificates.gp");
read("hensel-unit-residues.gp");w77EvaluateControl();
F=Polrev([1347937, 899612, -3008190, -228124, -597503]);print("FORM ",F);w77CertUnit(F);
quit
