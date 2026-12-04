\\ Construct the same degree-18 field in a smaller generic presentation.
small43=(polcompositum(red[1],red[1])); pol18=select(s->poldegree(s)==18,small43)[1]; pol18=polredbest(pol18);
print("Polynomial ",pol18);
bn18=bnfinit(pol18,1);
print("Degree ",poldegree(bn18.pol)," discriminant ",bn18.disc," tentative ordinary class group ",bn18.cyc," signature ",bn18.sign);
