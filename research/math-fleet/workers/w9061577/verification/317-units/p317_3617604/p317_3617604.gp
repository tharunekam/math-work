default(parisizemax,1800000000);
default(parisize,64000000);
read("unit-ideal-certificates.gp");read("hensel-unit-residues.gp");w77EvaluateControl();
F=Polrev([502753, -3832180, -2925678, -7468, -1404527]);print("FORM ",F);w77CertUnit(F);
quit
