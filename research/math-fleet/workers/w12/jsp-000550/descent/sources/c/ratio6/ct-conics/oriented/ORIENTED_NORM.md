# Two explicit norm maps and fourteen reciprocal factors

Put \(M=K(\sqrt A)\) for the degree-15 field and integral coefficient in SECOND_REDUCTION.md. To recover the third Fisher quartic for \(c,h_{40}\), it suffices to produce \(w\in M\) with \(N(w)=B\). This packet supplies two exact changes of target, an explicit independent norm unit, and a finite factorization of the remaining target.

The files give \(z_0=X_0+Y_0\sqrt A\), \(z_1=X_1+Y_1\sqrt A\), and scalar targets \(B',T\), with field identities
\[
 N(z_0)=BB',\qquad N(z_1)=B'T.
\]
The absolute norm of \(B'\) is \(3\cdot621077860407229\). Its ideal has two distinct degree-one, exponent-one factors, both split in \(M/K\). To discover \(z_1\), we oriented the prime of norm \(621077860407229\) in the maximal order of \(M\), reduced the resulting 30-dimensional integral lattice, then screened products of absolute embeddings of its short sums. Candidate selection has no role in verification. The stored pair \(X_1,Y_1\) verifies the exact norm equation and the complete factorization of the fractional ideal of \(T\) identifies the odd valuations.

Those places, in replay order, are the two dyadic degree-one primes, two places above 3 of degrees one and two, and the degree-one places above \(37,47,107,173,293,8431,17977\). The largest ideal norm is 17977. An additional exact norm witness gives the unramified unit squareclass \(\chi\) by reversing a norm equation over the previously computed unramified quadratic field.

The factor data gives fourteen explicit integral elements \(b_i\) and \(s\in K^\times\) satisfying
\[
 T=s^2\prod_{i=1}^{14}b_i .
\]
The replay checks this identity, all fourteen relative discriminant ideal norms, and local solubility at every place by the global Hilbert-symbol test. For any exact witnesses \(u_i^2-b_i v_i^2=A\), the elements
\[
 w_i=(u_i+\sqrt A)/v_i,\qquad w_T=s\prod_iw_i,\qquad
 w'=z_1/w_T,\qquad w=z_0/w'
\]
have norms \(b_i,T,B',B\), respectively. Every \(v_i\) is nonzero because the norm of \(A\) to the rationals is negative. The largest two reciprocal discriminant norms in this factorization are \(33554432\) and \(37748736\). The other twelve range from 576 to 3566313. The standalone Magma input addresses the first factor of discriminant norm 576. Its output requires independent exact field substitution.

This packet proves the maps and the factorization. It supplies no target norm-\(B\) element or value for the intended pairing.

## Replay

Run the following from this directory with PARI/GP 2.17.2 and require empty stderr.

    sha256sum -c ORIENTED_SHA256SUMS
    gp -fq -s 410M reciprocal_factors.gp > /tmp/c6-oriented.txt
    cmp /tmp/c6-oriented.txt reciprocal_receipt.txt

The first two lines give the separate Legendre receipt and the first four give the cofactor receipt.
