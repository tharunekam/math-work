default(parisizemax,1800000000);
default(parisize,64000000);
read("unit-ideal-certificates.gp");
F=Polrev([39112, -804240, -1080540, -437868, -236727]);print("FORM ",F);w77CertUnit(F);
quit
