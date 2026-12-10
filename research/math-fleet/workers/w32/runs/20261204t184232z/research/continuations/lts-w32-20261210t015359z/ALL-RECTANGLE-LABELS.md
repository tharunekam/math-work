# Removing the clean-label restriction (correction and strengthening)

The preceding proof in NORM-RECTANGLE.md unnecessarily assumed clean labels to certify the two nonzero transformed sides. The exact same denominator and radius theorem holds for EVERY equal-norm rectangle label in the exact one-omission-per-block Gaussian type model, even dirty labels, without any extra prime condition.

Keep all notation from that proof: s=a+d=g*e, t=b+c=g*f, e and f coprime, D=N(e)=N(f). The transformed corners a'=f*a, b'=e*b, c'=e*c, d'=f*d satisfy a'+d'=b'+c'. The common ideal side divisibilities established there did not use cleanliness.

If the row side a'-c' vanishes, the parallelogram identity forces b'-d'=0 as well. Reduce f*a=e*c and f*d=e*b modulo the chosen omitted Gaussian prime pi_i. The exact point types give a,b nonzero, c,d zero in the field Z[i]/(pi_i). Hence both f and e vanish there, contradicting their Gaussian coprimality. The column side is identical after swapping b and c and replacing pi_i with rho_j. Thus both sides are nonzero even for dirty labels, and have the same exact norm lower bounds q/P, q/Q. No other part of the proof required cleanliness.

For every actual equal-norm rectangle label L, therefore:
  C <= 4 X D; D | (L/M); M*D <= L <= 4X;
  C*M <= 4X*L <= 16X^2, equivalently 4X >= M*sqrt(P+Q).
Here P,Q are products of the two omitted row and column primes respectively, M=q/(P*Q), C=q/P+q/Q, X=R^2. This also excludes unit rotations below the old vector threshold, for dirty as well as clean labels.

This strengthens only equal-norm coincidences between the two opposite-diagonal type matchings. It is not a lower bound on arbitrary dirty-label coincidences across unrelated fingerprints. Dirty labels may still allow new cross-type overlaps, so the root is not settled.

The separate replay script extends the earlier Gaussian Euclidean gcd checks to ALL equal-norm rectangle labels. Across the same 22 saved configurations (including repeated controls), 51 clean and 5 dirty equality-budget instances pass. Exact type residue and complete ordered distance recounts remain identical. The field cancellation interface DirtyRectangle.lean is standalone, uncompiled, and not yet added to the 522 candidate already queued. The earlier ordinary proof's restriction is superseded here; its arithmetic budget and Lean interfaces remain correct. Review is same-worker, not external independent review.
