default(parisizemax,1800000000);
default(parisize,64000000);
read("unit-ideal-certificates.gp");
F=Polrev([1803841, -584296, -800490, -40744, -26303]);print("FORM ",F);w77CertUnit(F);
quit
