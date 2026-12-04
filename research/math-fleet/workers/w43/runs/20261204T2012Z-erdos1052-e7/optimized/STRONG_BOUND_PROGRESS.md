# Stronger exponent-seven bounds

`SevenMersenneTail.lean` is verified against the pinned Lean/Mathlib environment. Prime Mersenne roots other than3 have odd exponents, hence increasing such roots grow by at least4q+3. The finite product of their base path potentials is at most3(t+1)/(3t−5). The final theorem's recursive audit lists exactly propext, Classical.choice and Quot.sound. The first1536MiB attempt reached the explicit memory limit; the2048MiB check passed. Both attempts are retained.

`SevenModThreePotential.lean` separately compiles. Its stronger weight is2(q+1)/(2q−1) whenq is2mod3, because a prime successor cannot equal2q−1. Its independent full audit timed out; the integrated Strong theorem will perform the decisive recursive axiom audit. No passing audit is claimed for that timeout.

`SevenHighStrong.lean` has now passed its integrated soundness check; see HIGH_STRONG_VERIFICATION.md. It combines the modulo-three potential, a reserved large seed factor, and the proved Mersenne tail. In the absence of a known seed, the three-class factor is nowH(w)^(c−1), because the large seed cannot be a pure three-bottom; otherwise it isH(w)^c. The exact target remains incomplete.
