default(parisizemax,1800000000);
default(parisize,64000000);
read("unit-ideal-certificates.gp");read("hensel-unit-residues.gp");w77EvaluateControl();
F=Polrev([-944287, -7543388, -565038, -14468, -719]);print("FORM ",F);w77CertUnit(F);
quit
