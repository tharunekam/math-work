default(parisizemax,2000000000);
read("verification/complete-unit-ideal-screen/unit-ideal-certificates.gp");
forms258=[[-145847,-5996,43884,-36224,728],[-318143,-655224,1758,-792,-407],[-99079,43896,43422,35832,-2383]];
caseIndex258=if(getenv("W77_CASE"),eval(getenv("W77_CASE")),1);
F=Polrev(forms258[caseIndex258]);print("signed j=-258 case ",[1,3,5][caseIndex258]," unit ",F);w77CertUnit(F);print("COMPLETE");
