# Overlap of top-rank multisets in the period-one case

Paper consequence of the bounded-rank periodicity proposition and the independently established simultaneous subtuple saturation in coin/fresh/LOCAL_OBSTRUCTIONS.md. This concerns a putative p=1 system and does not exclude it.

Choose n_j→∞ with rank H everywhere on [n_j−j,n_j+j]. Write M_j=R(n_j), and fix d>0. If c>0 entries, counted with multiplicity, are common to M_j and R(n_j+d), remove c such entries to form U_j⊂M_j of size H−c. Removing the same entries from R(n_j+d) gives a shortest representation of sum(U_j)+d of size H−c. But simultaneous subtuple saturation gives

    R(sum(U_j)+d)=U_j+binary(d)

whenever d<2^c and j is sufficiently large. This has H−c+wt(d)>H−c entries, a contradiction. Removing all H entries cannot arise for d>0 since that would make the two multisets equal. For each fixed d and all sufficiently large j, the multiplicity of the multiset intersection is at most floor(log₂ d). In particular neighboring top-rank optima are disjoint.

There is also a step-size version. Fix denominations s and 2s (e.g. a fixed power of two through B/2). Points of rank H meet every bounded-length progression with fixed step s and sufficiently many terms, with a uniform length bound depending on s. Indeed the rank-deficient set has upper Banach density zero, whereas an arbitrarily long progression of step s in that set would give intervals of arbitrarily large length and density at least 1/s. Finite initial exceptions can be discarded.

For every (H−1)-submultiset U_j of M_j, let m be the first positive index with f(sum(U_j)+m s)=H. Existence with a bound m≤C(s) follows from the preceding paragraph. By the full plateau assumption and the deletion argument in LOCAL_OBSTRUCTIONS.md, every optimum within these uniformly bounded offsets contains at least H−1 coins greater than 2s for all sufficiently large j. If m≥2, strict record along this arithmetic progression and uniqueness force both s and 2s into its optimum: the predecessor at each such step has rank at most H−1. This would require H+1 coins, a contradiction. Hence m=1, and appending s to U_j attains H. It follows that M_j and R(n_j+s) are disjoint for all sufficiently large j, since any shared coin could be deleted to give a size H−1 representation of sum(U_j)+s.

The same argument works with a dyadic chain s,2s,… and the corresponding number of protected large coins, if the chain is long enough to force the first hit into the desired window. No such chain for general s is assumed here.
