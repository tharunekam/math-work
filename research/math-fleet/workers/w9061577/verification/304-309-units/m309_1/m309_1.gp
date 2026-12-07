default(parisizemax,1800000000);
default(parisize,64000000);
read("unit-ideal-certificates.gp");read("hensel-unit-residues.gp");w77EvaluateControl();
F=Polrev([-795343, -64182488, 2290740, -27248, 100]);print("FORM ",F);w77CertUnit(F);
quit
