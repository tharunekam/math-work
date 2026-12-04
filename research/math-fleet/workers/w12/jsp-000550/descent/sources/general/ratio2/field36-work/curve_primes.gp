{
for(i=1,2,
 my(ee=qtwo[i][5],coeffs=[ee.a2,ee.a4,ee.a6]);
 my(bb=vector(3,j,denominator(nfalgtobasis(pairnf,coeffs[j]))));
 print("TWIST ",[4,7][i]," denom ",factor(lcm(bb))," delta norm valuations ",factor(abs(nfeltnorm(pairnf,ee.disc)))));
}
