# Independent integration review for mo-259626

Reviewed the immutable LocalBoundIntegration.lean from worker commit 923c76f505aea4d03df3ee68d55add6576ffb50b against the registered LocalBound in canonical commit 3cd95fc707175353d1db552269b7b226c0c76be1. This review concerns the arithmetic assembly, independently of the proof of the geometric discrepancy premise.

For accepted residue vectors $G$ and their complement $H$, let $c(v)$ count their ball fibres. The signed discrepancy equals $\sum_{v\in G,w\in H}(c(v)-c(w))$. The hypothesis $|c(v)-c(w)|\le D$ bounds its absolute value by $|G||H|D$. Nonnegativity of $D$ gives the registered upper bound $(|G|+|H|)\min(|G|,|H|)D$, including empty and full $G$. The sum of all fibre weights is exactly the ball cardinality. There are $q^k$ residue vectors, so $|H|=q^k-|G|$.

The map from an integer point to its residues uses nonnegative Euclidean remainders and $q>0$. Mapping integer polynomial evaluation to $\mathbb Z/q\mathbb Z$ proves that its accepted-vector preimage equals the original polynomial test, including composite $q$ and $q=1$. The proof handles every polynomial, every accepted set and the stated finite ball. The hypothesis uses the identical absolute pairwise discrepancy, the same casts, and the same order of arguments as the geometric module.

I found no mathematical or target-fidelity defect. The pinned sources confirm the exact API signatures used for MvPolynomial.map_eval, ZMod.intCast_eq_intCast_iff', and Finset.sum_card_fiberwise_eq_card_filter. This review supplies neither the geometric argument nor the independent ValueGaps proof. Run 47407111432 checked the integration module separately; full-target acceptance is determined by the original checker on the assembled candidate.
