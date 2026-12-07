default(parisizemax,1800000000);
default(parisize,64000000);
read("unit-ideal-certificates.gp");
F=Polrev([201753, -1041300, 746820, 20304, -256568]);print("FORM ",F);w77CertUnit(F);
quit
