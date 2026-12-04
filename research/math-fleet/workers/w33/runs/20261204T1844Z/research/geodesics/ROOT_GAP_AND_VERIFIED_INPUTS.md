# Exact root gap after verifying the canonical face count

W33 owns Erdos86.erdos_86, the unrestricted root. The candidate still has one placeholder. There is no official root check or upstream root PR. At 23:24 UTC the exact proof path was absent on upstream f51e3721b13fb5ff42c8969ab0ba8e01be5a0da8; none of 18 inspected open PR heads changed that path.

For square-free H⊆Q_n write N=2^n, ρ=2e(H)/(nN), h(v)=2d_H(v)−n and D=a_0−a_(2,opp). The two a's count ordinary geometric squares once: a_0 counts empties, a_(2,opp) squares with precisely two retained opposite edges. With the original pinned imports, run 47446378977 checked signed_degree_energy_eq_canonical_counts, giving

    Σ_v h(v)^2 = nN + 8D,       (2ρ−1)n = N^(−1) Σ_v h(v).

Thus ρ≥1/2+δ implies D ≥ N(4δ²n²−n)/8 by Jensen. To exclude every fixed positive limiting surplus, it suffices to show D_+ = o(N n²) for one sequence of true global edge maximizers in unbounded dimensions. The maximum densities are nonincreasing in dimension by restriction and averaging. One may choose minimum-energy maximizers without changing their densities. No converse from the root to vanishing normalized energy is assumed: a small mean does not force a small variance.

The promising comparison must control the difference between empty and opposite squares, or the mean bias directly. Many empty squares and recurrence of fixed patterns are consequences of a hypothetical counterexample, not contradictions.

* Run 47446378977 at 6b10220f4f57c7ebb2a72c357ded3bb7c3775516 passed CanonicalFaceCount (93 declarations) and CertificateDirection (73); 97 distinct audited declarations across both. The separate parity-gated subcube replacement file had one parity rewrite failure in that run; after correction, run 47447475013 checked all 20 requested declarations in that file, including global_fixedBits_replacement_bound. Run 47445363268 passed the four independent abstract pair bounds.
* The verified near-certificate estimate holds on every square-free cube. The independently verified Lean subcube replacement argument additionally uses true global edge optimality. A nearly open direction on even one subcube of codimension o(n), along unbounded dimensions in exact maxima, would suffice. No such direction has been produced.
* Exact extremality within the odd-sign class does not suffice for short positive certificates. The regular recursion at n=4^h needs 2(n−1)/3 transverse fixed bits, while its surplus is only 1/(2√n). Inclusion-maximal graphs can also be arbitrarily close to an unrestricted maximum yet have no short exact certificate.
* Fixed surplus forces the same labels of an empty rectangle at every corner of some fixed-dimensional paired-flip diagonal cube, with positive labeled density. Interior edits in those distance-two fibers do not interact on any square. A profitable joint comparison must change the crossing edges, introduce other intervening fibers, or use different geometry.
* A fixed positive excess forces a smooth observation to see missing directions: every signal supported on a single open-direction set has a positive fraction of Fourier energy outside any one frequency ball of radius o(n). No inverse theorem forcing concentration is known. Unateness of every directional indicator gives vanishing density, but arbitrary cube graphs need not be unate.

Seek an argument that actually excludes the quadratic-scale D above for one sequence of true maxima. Check proposed inequalities against the exact small witnesses and the regular signed constructions. Do not promote a restricted theorem, a failed finite search or an ordinary manuscript to an upstream root solution.
