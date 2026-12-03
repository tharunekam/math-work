# Independent review: larger_prime_zero_of_ratio

**Source review passes; compilation is still required.** The frozen source SHA256 is `638eccf3b99a5ca244d2fb0b62dd7d3fc499e34ebb159472c68a3aff3f1af59f`, and the guard SHA256 is `54556ec01dc7c0fb2be22b5fa939cf2d9eb6fd3977893f5a2768a7f8c8e6e5df`.

For 1<=c and primes c<p<q, if 2*c*p<=q then v_q(C(cpq+c-1))=0.

Equality q=2*c*p is impossible: p divides prime q, so p=1 or p=q, contradicting primality and p<q.

Therefore 2*c*p<q. Since c<=c*p and c>=1, 2*(c-1)<q. These are exactly the two strict block bounds required.

If 2*n<r, factorial valuations at n and 2*n vanish, and the checked central-binomial factorial identity yields V_r(n)=0, without requiring r prime.

At the q-block decomposition q*(c*p)+(c-1), both low/high valuations vanish, and floor(2*(c-1)/q)=0 annihilates the boundary correction.

The named guard repeats the same implicit natural binders and all six hypotheses; its only body is the root-qualified source theorem. The conclusion concerns a single larger prime, not the whole window.

The first 5,514 bytes are the exact previously checked BoundaryCarry source. The two new private lemmas and the selected public theorem have not yet been compiled. The unchanged deployed adapter accepts the bytes and generates exactly two source/guard axiom reports. No copied declaration is counted as new.

Necessary local ratio condition. It gives no simultaneous endpoint, full-window divisibility, prime-pair construction, or catalog closure.
