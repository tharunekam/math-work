# Independent review: pair_classification

**Source review passes; compilation is still required.** The frozen source SHA256 is `8b9c55cf2e3ccdd78c54f080453e5be96be88cdfbe24bb16da009fcf75ebc80b`, and the guard SHA256 is `6f72ca88b80ca5417d1deac95fc21b0f3b8134a2b252bac44e4ce6eea6f29ecd`.

For c>=1 and primes 4*c^2<p<q<2*c*p, the p and q valuations of C(cpq+c-1) equal floor(2*(cq mod p)/p) and floor(2*(cp mod q)/q). Both primes are paid iff their doubled cofactor remainders reach their respective primes.

For b<p, the one-digit factorial recurrence gives v_p((2b)!)=floor(2b/p), because that quotient is <2<=p. Subtracting twice the zero valuation of b! yields the exact low-digit central-binomial valuation.

The private shifted-cofactor lemma applies the checked block identity twice. The outer low digit has 2*j<p, so its valuation and incoming-carry coefficient vanish. For the inner split of Q, 2*floor(Q/p)+1<p kills both the high-block valuation and the factorization of the correction integer. Thus only floor(2*(Q mod p)/p) remains.

For the p-side Q=cq, q<2cp gives floor(cq/p)<2*c^2. Hence 2*floor(cq/p)+1<4*c^2<p. This strict inequality is sufficient to exclude every additional high carry, including correction-factor carries.

For the q-side Q=cp, p<q and c>0 imply floor(cp/q)<c. The assumption 4*c^2<p<q and c<=c^2 yields 2*floor(cp/q)+1<q. The same size hypothesis gives 2*(c-1)<p<q.

The final equivalence is exactly the positive-divisor division comparison 1<=A/p iff p<=A, applied to the two proved valuation formulas. Prime positivity discharges each divisor condition.

The guard reproduces every hypothesis, both valuation equalities, and the conjunction/payment equivalence. Its root-qualified theorem reference cannot silently choose a weaker independently authored statement.

The sufficiently-large-prime assumption is material: c=2,p=5,q=11,n=111 has actual p-valuation 1 but the low cofactor remainder predicts 0, so omitting it would be false.

The first 5,514 bytes are the exact previously checked BoundaryCarry source. The two new private lemmas and the selected public theorem have not yet been compiled. The unchanged deployed adapter accepts the bytes and generates exactly two source/guard axiom reports. No copied declaration is counted as new.

Exact local valuation and payment classification inside the strict ratio range and 4*c^2<p. The separate ratio-boundary theorem handles q>=2cp. Neither supplies simultaneous prime-pair endpoints or full-window divisibility.
