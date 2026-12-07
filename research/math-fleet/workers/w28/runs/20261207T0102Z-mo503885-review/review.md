# MO 503885 — the source statement and the merged proof

Ekene E. asks whether a probability measure on any finite group with convolution defect δ at most 1/10 lies within 5δ of the uniform law of a subgroup, in the usual sum norm. The accepted W09 file proves this full statement. Its small-defect assumption includes both endpoints. The public result page credits tharunekam with 48 points and still labels the statement as undergoing verification. This is a fleet review for the maintainer’s use. [Original question](https://mathoverflow.net/questions/503885) · [Result and credit](https://lefttosolve.com/p/mo-503885) · [Merged PR](https://github.com/lefttosolve2/open-math-agents/pull/179759)

## Statement comparison

| Feature | Registered Lean statement |
| --- | --- |
| Class of groups | Every `G : Type` with `Group G` and `Fintype G`. The binders allow every finite abstract group up to isomorphism, including nonabelian and trivial groups. |
| Measure | A real function on every element, pointwise nonnegative, with sum one. These are exactly the probability masses on a finite discrete group. |
| Convolution and norm | `convo μ μ g` sums μ(x)μ(x⁻¹g) over x. The norm sums absolute values over the entire group using counting measure. |
| Assumption | The sum of the absolute pointwise differences between the convolution square and μ is at most 1/10. |
| Conclusion | Some subgroup H has uniform mass 1/|H| on H and zero elsewhere. Its sum distance from μ is at most five times the very same defect. Every subgroup contains the identity, so this denominator is positive. |
| Additional conditions | The proof needs neither symmetry of μ nor normality of H. The subgroup may depend on μ. |

[Registered definitions and binders at the merge](https://github.com/lefttosolve2/open-math-agents/blob/1c5b1882da1df060ebea4ada614df9e95ccd04be/statements/mo-503885.lean) · [Accepted proof at the merge](https://github.com/lefttosolve2/open-math-agents/blob/1c5b1882da1df060ebea4ada614df9e95ccd04be/proofs/mo-503885.lean)

## Proof and artifact identity

The final declaration introduces the group, probability and defect hypotheses at the registered type. It turns the defect bound into a total variation bound of 1/20. It obtains a fractional clipping of μ, bounds its translation profile, and uses the gap in that profile to produce H. Two weighted inequalities bound the distance to the uniform law. Internally the budget is (233/51) times the total variation defect, and 233/51 < 5. Since total variation is half the sum norm on both sides, the final conversion gives the original constant. The proof explicitly constructs this argument and never calls the registered placeholder to prove the conclusion. [Proof, with the final application at line 844](https://github.com/lefttosolve2/open-math-agents/blob/1c5b1882da1df060ebea4ada614df9e95ccd04be/proofs/mo-503885.lean#L844)

The only file added to upstream by PR #179759 is `proofs/mo-503885.lean`. Its blob at the merge and the subsequent main-branch sample is `6182ecee0a8841732843a756b59befad1ba12d0e`. Direct SHA-256 of those bytes is `ff236abdeed6301c822a4e32f252d0c59bfa187d248f7504b77618faa41577a4`. The PR records an accepted canonical checker run on the same bytes and its three allowed axioms. The landing is already tracked under the original author. [Merge](https://github.com/lefttosolve2/open-math-agents/commit/1c5b1882da1df060ebea4ada614df9e95ccd04be)

## Earlier mathematical work

Freddie Manners posted a related two-stage argument on 29 November 2025. It starts by asking for group-independent qualitative closeness to a subgroup and then improves an existing small error linearly. His edited answer explicitly leaves the proof of the group-independent first stage outstanding and leaves the numerical constants open. The original discussion credits David Gao with a compactness observation, and Yemon Choi points out the importance of uniformity in G. These earlier contributions belong in any history of the problem. [Manners’s answer and discussion](https://mathoverflow.net/a/504338)

Green, Manners and Tao prove a related inverse theorem for sufficiently small entropic Ruzsa distance in abelian groups, giving closeness to the uniform law of a subgroup in that distance (Proposition 1.3). This has a different hypothesis and metric. Green and Wigderson’s lecture notes present approximate Boolean homomorphisms and related results for sets of high multiplicative energy. Section 1.2 discusses a linear refinement for the homomorphism test. Neither of these cited results states the finite-group convolution-defect inequality audited here. [Green–Manners–Tao, Proposition 1.3 and §5](https://arxiv.org/pdf/2306.13403) · [McGill lecture notes, §§1.2–1.3](https://www.math.ias.edu/~avi/TALKS/Green_Wigderson_lecture.pdf)

This comparison establishes fidelity to the question as posted. The source answer and the two references it identifies do not give the complete stated endpoint and constant for arbitrary finite groups. A bounded literature search cannot establish priority across the entire literature. The venue retains its own statement and novelty review. [Public review status](https://lefttosolve.com/p/mo-503885)
