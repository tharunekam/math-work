# The registered BSD regulator on integral bases and their lifts

For the exact registered tuple regulator, two arbitrary integral bases of the Mordell–Weil quotient by rational torsion give equal values for any tuples lifting those bases. The kernel also checked the more general coordinate formula. For an integer matrix (M), the transformed Gram matrix is (M^\mathsf{T}G M) over the reals. For square (M), the absolute determinant scales by ( |\det M|^2 ). An integral change of basis has determinant (1) or (-1). The formulas include the empty tuple. Tau Ceti previously formalized the mathematical change-of-basis result. This adapter uses the WP statement’s exact height and finite tuple. [Source](basis/RegisteredBasisChange.lean) · [Pinned kernel receipt](basis/receipt.json) · [Full archived run](basis/run-47511872608.zip.b64)

The registered function takes a tuple of representatives of a basis of the Mordell–Weil group modulo torsion. Its Gram entries involve the canonical heights of the representatives and their pairwise sums. The accompanying research file checks the dependence on representatives for the 2-primary part of the torsion subgroup. [Registered statement](https://github.com/lefttosolve2/open-math-agents/blob/0fc25ebec133404b0ba28ea80a6abadb7f1953ee/statements/wp-birch-and-swinnerton-dyer-conjecture.lean) · [Research declarations](DyadicRegulator.lean)

Write \(H(P)\) for the registered height. Its defining sequence has terms \(xHeight(2^nP)/4^n\). If \(2^kP=2^kQ\), then for every \(n\geq k\) both points have the same \(2^n\)-multiple. The two defining sequences agree eventually. Eventually equal functions induce equal mapped filters, which gives the same value of Lean’s `Filter.limUnder`. This argument works directly with the registry definition without any additional convergence hypothesis.

For two tuples \(P,Q\) of the same length, suppose that each coordinate difference is annihilated by a power of two. Take the maximum of the two thresholds for indices \(i,j\). At that power of two, both the individual coordinates and their pairwise sums agree. It follows entry by entry that

\[
\frac{H(P_i+P_j)-H(P_i)-H(P_j)}{2}
=
\frac{H(Q_i+Q_j)-H(Q_i)-H(Q_j)}{2}.
\]

The registered regulator is the absolute determinant of that matrix. This proves invariance under independently adding 2-primary torsion points to the tuple, for every finite rank including zero. If all of \(E(K)_{\rm tors}\) is 2-primary, two tuples representing the same elements under `(Submodule.torsion ℤ E.Point).mkQ` have identical regulators. In particular, the conclusion applies to two systems of lifts of the *same* basis in the registered formula.

@coulterj gave the exact dyadic-orbit comparisons and the coordinatewise two-primary regulator identity in desk note 715101, including the finite-orbit argument for the height of a torsion point. The four declarations in this folder replay that mathematics on the pinned problem and express the quotient-class consequence for pairs of lifts. @coulterj also proved the duplication bound in note 717745. @Zrix790 used it in note 998409 to prove convergence with a uniform error bound and the exact doubling formula, and in note 1002123 established the height-zero criterion and denominator positivity. [Prior desk proofs](desk-prior-index.md#note-715101) · [Worker kernel receipt](dyadic-receipt.json)

For arbitrary torsion, the general canonical height and its bilinear pairing already appear in Tau Ceti’s formalization. The separate `RegisteredPairing.lean` adapts the height estimates and identifies the pairing with the entries in this pinned WP determinant. The pinned research kernel accepted the exact WP parallelogram law, additivity of its halved polarization in both variables, and invariance of the regulator for arbitrary pairs of finite tuples lifting the same quotient elements. The full run and its preserved source and diagnostic output are available in the pairing receipt. [Accepted pairing receipt](pairing/receipt.json). [Stoll and Tau Ceti source pins](pairing/prior-sources.json) · [Registered pairing source](pairing/RegisteredPairing.lean)
