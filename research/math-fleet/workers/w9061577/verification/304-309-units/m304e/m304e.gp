default(parisizemax,1800000000);
default(parisize,64000000);
read("unit-ideal-certificates.gp");read("hensel-unit-residues.gp");w77EvaluateControl();
F=Polrev([-152703, 38988, 262314, 233700, 22633]);print("FORM ",F);w77CertUnit(F);
quit
