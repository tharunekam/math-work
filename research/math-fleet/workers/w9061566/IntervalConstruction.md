# A long interval with bounded ordered representations

The finite-plane construction below is Ruzsa’s three-parabola construction. Multiplying its second coordinate by 2 changes our coefficient set {2,3,3/2} into his {4,6,3}. His 1990 Theorem 1 already proves the moving-interval obstruction with the same cardinality and multiplicity constants, a longer covered interval and additional difference estimates. The lift below is included as a reproducible comparison for the digit-width argument. See Imre Z. Ruzsa, [A Just Basis](https://doi.org/10.1007/BF01302934), Lemma 2.2 and Theorem 1.

This construction tests how much information is lost by replacing an additive basis with a single dense finite slice. For every prime p>7 with 2 a quadratic nonresidue modulo p there is an explicit set A of at most 12p nonnegative integers below 2p²+p such that A+A contains the entire interval [p²+p,2p²+p), and every integer has at most 288 ordered representations. The threshold where coverage starts grows with p.

## Three parabolas

Work first in the additive group of the plane over the field of p elements. Take the union of the graphs y=cx² for c in {2,3,3/2}. For a requested sum (s,t), a pair using the graphs of a and b must solve

    t = a x² + b(s−x)²
      = (a+b)(x−bs/(a+b))² + ab s²/(a+b).

All six unordered coefficient sums a+b are nonzero for p>7. For (a,b)=(2,2) and (3,3/2), the last coefficient ab/(a+b) is 1 in both cases. The two quadratic leading coefficients 4 and 9/2 have opposite square classes by hypothesis. Thus any value t−s², including zero, is attained by at least one of the two equations. The three-graph set is an additive basis in the finite plane. For each fixed s,t and each of the nine ordered coefficient pairs there are at most two possibilities for x. Hence the number of ordered representations is at most 18. Shared graph points can only decrease the count.

## Lifting to nonnegative integers

Use canonical representatives x,y in [0,p) for field elements and put B={x+py : (x,y) is in the three-graph set}. Write N=p² and let A=B+{0,p,N,N+p}. Its cardinality is at most 12p and its maximum is at most 2N+p−1.

For 0≤r<N, write r=s+pt, with 0≤s,t<p. Choose a representing pair in the finite plane for (s,t). Its canonical integer coordinates have sums s+ep and t+fp with e,f in {0,1}. The corresponding pair of integers in B sums to r+ep+fN. Adding (1−e)p+(1−f)N to one operand supplies the required sum r+p+N in A+A.

For the representation upper bound, write an element of A as x+py+up+vN, with u,v in {0,1}. Counting such encodings bounds the number of actual representations from above. For a fixed integer z, use its least nonnegative residue s modulo p. Choose the first and second coefficients (nine choices), first and second u (four choices) and the carry e in x+x'=s+ep (two choices). Reducing the remaining equation modulo p fixes y+y' modulo p. The quadratic equation then gives at most two x, hence at most two ordered pairs of low coordinates. Once all these data are fixed, v+v' is determined exactly. Each value has at most two ordered binary decompositions. Thus at most 9·4·2·2·2=288 encodings yield z. The argument also covers all z outside the displayed coverage interval.

This gives finite sets of square-root size with bounded multiplicities and no holes anywhere on the specified interval. The same separator and digit-width lower bounds apply after substituting |X|²≥p², since p² distinct target sums have to be covered. A proof of Erdős 28 must use compatibility between scales, or another feature beyond dense coverage on one interval whose endpoints grow together. These examples make no assertion about the feasibility of combining infinitely many such sets without accumulating additional representations.
