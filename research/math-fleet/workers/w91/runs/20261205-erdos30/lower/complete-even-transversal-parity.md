# Antipodal transversals and complete even-height Sidon graphs

For a complete Sidon graph of a map from the cyclic group of order 2m−1 to the cyclic group of order 2m, the derivative at each nonidentity lag is injective. It sums to zero by cyclic translation and therefore omits precisely the antipode m. The ordered-pair difference counts by output difference are 4m−3 at 0, zero at m, and 2m−2 elsewhere.

Let c be the multiplicity of each attained value. No two attained values differ by m, so there are at most m. The first moment is 2m−1 and the second is 4m−3. Since c²+2≥3c for every positive integer c, summing gives at least m attained values. Equality throughout forces all c to be 1 or 2. The first moment then gives exactly one singleton. Translate the outputs to place the singleton at 0. Their support S is now an antipodal transversal containing 0, with multiplicity function c=2·1_S−1_{0}.

Write I(r)=|{s∈S:s+r∈S}| and e(r)=1_S(r). For r other than 0 and m, expand the ordered-pair count Σ c(s)c(s+r) to get

    2 I(r)=m−1+e(r)+e(−r).

The cross-terms arise only at s=0 and s=−r, which are distinct. This formula also allows both signs to coincide when their residue classes agree.

For any r, translate S by r then fold every element outside S back by adding m. This acts as a permutation on S because it induces the translation of all m classes modulo m. Summing in the cyclic group of order 2m gives

    m r + m(m−I(r)) = 0  (mod 2m).

Consequently m−I(r) and r have the same parity. This global parity argument applies to arbitrary antipodal transversals. The source SidonTransversalParity.lean proves the finite additive-group sum identity directly by injectivity of the folded map and cancellation.

If m is even, the displayed formula forces e(r)+e(−r)=1, hence I(r)=m/2, at every nonzero non-antipodal r. For even m>2 this fails the parity test at r=1 and r=2.

If m is odd, e(r)=e(−r) and I(r)=(m−1)/2+e(r). Thus e(r)≡(m+1)/2−r (mod 2) away from 0 and m. When (m+1)/2 is odd the support is exactly the even residues, because 0 belongs and m is odd and excluded. For m>1, I(2)=m, whereas the difference count demands (m+1)/2. When (m+1)/2 is even, the support is {0} together with all odd residues except m. In this case I(2)=m−2 for m≥3: there are m−2 odd starting values for which neither it nor its translate by 2 is m, and the translate of 0 is a nonzero even residue. The difference count demands (m−1)/2 and gives m=3.

This excludes every even graph height except 2,4,6. The normalized examples [0], [0,1,1], [0,1,−1,−1,1] attain those three heights. The argument concerns arbitrary output multiplicities; a partial graph may evade these obstructions. It settles this construction case, not the all-integer lower bound in Erdős 30.
