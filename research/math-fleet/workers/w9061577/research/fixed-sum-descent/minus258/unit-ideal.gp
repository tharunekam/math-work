default(parisizemax,2000000000);
read("verification/complete-unit-ideal-screen/unit-ideal-certificates.gp");
forms258=[[-145847,-5996,43884,-36224,728],[-318143,-655224,1758,-792,-407],[-99079,43896,43422,35832,-2383]];
iferr(I=eval(getenv("W77_CASE")),err,I=1);
F=Polrev(forms258[I]);print("signed j=-258 case ",[1,3,5][I]," unit ",F);w77CertUnit(F);print("COMPLETE");
