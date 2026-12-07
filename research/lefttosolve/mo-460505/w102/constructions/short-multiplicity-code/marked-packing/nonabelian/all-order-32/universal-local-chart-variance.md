# Local chart variance on each of the 72 nonpivot quadrangles

Fix any one of the 72 original nonpivot marked host planes B in the 32-mark equality geometry. Write ell for the number of collinear triples among the 32 marks after projection from the pivot. For the 27 missing-pivot hyperplanes containing B, let n be the number of original positive marks present. Their mean n is 40/3.

The four marks on B contribute four to every chart. Every projected mark outside B is outside its projected projective plane. Indeed the plane contains a quadrangle from B; any point of PG(2,3) outside a quadrangle lies on a secant. Otherwise it extends the quadrangle to a five-cap, impossible: four lines through any point of a supposed five-cap would each contain a second cap point, so every line meeting the cap would meet it in exactly two; the lines through an external point would then partition five elements into pairs. A projected mark on a secant through two B marks would create a projected collinear triple containing a covered pair, which the equality incidence geometry excludes.

Consequently each outside mark prescribes one affine plane among the 27 charts through B. There are 13 parallel classes of affine planes, three planes in each. Let m(d,t) count the outside marks prescribing offset t in parallel class d. Their 39 counts sum to 28. Define the nonnegative integer

    D(B) = (1/2) sum_d sum_(s<t) (m(d,s)-m(d,t))^2.

It is integral because each direction contributes a^2+b^2+c^2-ab-bc-ca. Each offset occurs at nine chart points, while offsets from different parallel classes occur jointly at exactly three. Thus their centered contributions are orthogonal over the 27 charts. In particular

    6 D(B) = sum_(charts through B) (n-40/3)^2.

Each chart with n marks contains exactly n-8 whole nonpivot blocks. Summing this identity over all 72 blocks, and using the first three factorial moments, gives

    sum_B D(B) = 288-27 ell.

For instance the per-chart expansion 54 D total = sum (n-8)(3n-40)^2 has binomial coefficients [-12800,3217,-570,54] in degrees 0,1,2,3 respectively. The universal bound ell<=7 and its proof are in universal-seven-collinear-triples.md.

Every D(B) is at least one since 28 is not divisible by three. At D(B)=1 there is exactly one direction in which the three offset multiplicities differ, with multiset {k,k,k+1}; every other direction has three identical counts. The alternate multiset {k,k+1,k+1} would give total congruent to two modulo three. In this case exactly eighteen of the 27 charts through B have 13 marks and nine have 14. Summing D(B)-1 gives 216-27 ell. Therefore at least 45 of the 72 blocks have this rigid offset pattern if ell=7, and at least 18 do if ell=6. No group action is needed.
