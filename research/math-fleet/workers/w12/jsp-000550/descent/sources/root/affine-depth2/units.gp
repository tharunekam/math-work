b=bnfinit(x^5-2,1);print("FIELD ",b.disc);print("UNITS ",b.fu);print("CERT ",bnfcertify(b));print("NORM ",vector(#b.fu,i,norm(b.fu[i])));
