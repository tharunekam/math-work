# Scope of the isolated-capacity transfer

The support faces 22015 and 54783 exhaust the faces, among the 640 strictly feasible residual masks, that the two-fifths isolated-capacity argument can cover in full by choosing the independent set A adaptively.

For each face S, take the normalized sum of all original primitive vertices supported in S. This single weighting strictly satisfies all the required linear bounds as explained in PROOF.md. For every nonempty independent subset A of S, compute the mass of its full neighborhood N(A) within S. Any decomposition into a retained set B anticomplete to A and discarded set D satisfies N(A)⊆D. Thus 2w(N(A))>3w(A) precludes the balance prerequisite of the transfer for every B.

The reader tests all 116,384 such pairs of a support and an independent subset. The only instances with 2w(N(A))≤3w(A) have A={14} and support 22015 or 54783. Every one of the other 638 faces has an explicit point outside every application of that criterion with nonempty A. This is a limitation of this particular proof technique. Individual weightings on those faces can still admit the transfer or other sparse-half certificates.

The full executable body of verify.mjs was run again on the bound Git inputs. Its receipt records both the repeated 193,818,516 polarized comparisons and the new independent-set tests. A separate implementation verified each vertex-pair and support stratum from the original data by propagating strict inequalities and support flags; its result confirmed the 42 equality pairs, one diagonal equality, and all 5,794 strict supports.
