default(parisizemax,1800000000);
default(parisize,64000000);
read("unit-ideal-certificates.gp");read("hensel-unit-residues.gp");w77EvaluateControl();
F=Polrev([-3415599, 7522488, 90252, 528, -92]);print("FORM ",F);w77CertUnit(F);
quit
