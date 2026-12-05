# Exact tests of isolated integer parameters on eleven candidate sections

The all-degree proof in the sibling chebyshev directory classifies square identities. Its intermediate norm equations also construct two sequences of positive integral candidate marks with compatible first and second factors. Here we ask the stronger arithmetic question for particular members: does any integer s≥2, no matter how large, make the last factor work?

As throughout, T=2s²−1,V=2T−1, T_m is the first Chebyshev polynomial, and m is odd. On branch g=0 set P=T_m(V)/V and N=(TVP²−1)/(T−1). To make the full product square one must have

    G=(2T+2)P²+(P²−1)/(T−1) square.

Indeed VC/T=V²G, C=1+(2T²−1)N. On g=1 set P²=[1+T_m(2V−1)]/(2V), N=(TP²−1)/(T−1) and G=2C. Then squarehood of G is again necessary for the complete cubic. For odd m the quantity called P² is a polynomial square by the Chebyshev identity 1+T_{2j+1}(Z)=(1+Z)(U_j(Z)−U_{j−1}(Z))², with U_{−1}=0. The first m=1 on each branch reproduces an already specified input.

For each listed choice the program exactly constructs the polynomial part H of √G at s=∞ by leading-coefficient cancellation over Q. The observed H has integral coefficients. Choose L=H or H−1 according to the sign of the remainder G−H². For each reported cutoff b, the three polynomials L(s+b), (G−L²)(s+b), ((L+1)²−G)(s+b) have nonnegative rational coefficients and strictly positive constant terms. Thus G is strictly between consecutive integral squares at every integer s≥b. Direct integer square roots decide each 2≤s<b; every potential success is checked against the original cubic.

All s≥2 are excluded for g=0, m=3,5,7,9 and for g=1, m=3,5,7,9,11,13,15. The exact cutoffs on the first branch were 5,125,3881,122457; on the second they were 2,3,7,21,64,198,621. None gave an extra positive mark in any of these eleven complete parameter ranges. Other exponents and unrelated inputs are outside this result.
