default(parisizemax,1800000000);
default(parisize,64000000);
read("unit-ideal-certificates.gp");
F=Polrev([135016, -1255792, 480228, 2852, -148967]);print("FORM ",F);w77CertUnit(F);
quit
