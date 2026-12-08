# Adjacent marked simplex faces and a sharper all-rank bound

Let r≥8, r≡2 (mod 6), let H be an r-graph omitting the (r+1)-clique, and use the notation of EVEN-RANK-PAIR-COVER.md. Set v=r+3, B=binom(v,2), mark each (r+1)-face Q with a(Q)=r-i(Q)≥2, and set Z=Σ_Q a(Q)(r+2-a(Q)) on a labelled v-set.

**An extra contribution for adjacent marks.** The congruence Σa≡2 (mod 3) implies Z≥2r. Every marked face contributes at least 2r because (a−2)(r−a)≥0. Index the B faces by their omitted pairs. Fix a tree on these pairs in which consecutive pairs meet. An explicit parent for {i,j}, i<j, is {0,j} if i>0 and {0,1} if i=0 and j>1. These edges form a tree with root {0,1}. If k≥1 faces are marked, the induced forest has at most k−1 edges. With k=0 the congruence gives the initial 2r directly. Thus

    Z ≥ 2r (1 + number of tree edges with two marked endpoints).

For a uniformly labelled v-set, each tree edge is distributed as the two different (r+1)-extensions of a uniform r-set, sampled without replacement. Write γ for the probability both are marked. For A=E a, D=E[i a], the resulting exact finite bound is

    2A + D ≥ 2r/B + 2r(1−1/B) γ.

**A compulsory joint probability.** Write p for the density and z for the probability that a uniform incident r-set is absent and its uniform (r+1)-extension is marked. Conditioned on a face Q, the r-set is absent with probability (a+1)/(r+1). Pointwise
r(a+1)·1[a≥2]/(r+1) ≥ a−a(r−a)/(r−1).
For a=0,1 the right side vanishes; for a≥2 it is at most a, and a≤r(a+1)/(r+1). Therefore rz≥A−D/(r−1).

Let m=n−r+1. Direct pair counting and Jensen, as in the companion derivation, give D≤(r+1)(r−1)p−r(r+1)(m p²−p)/(m−1). With p₀=(r−1)/r this gives

    r z ≥ 1/r + r(r+1)(p−p₀)²/(r−1) − r(r+1)p(1−p)/((r−1)(m−1)).

For each absent r-set count the number L of marked one-vertex extensions, out of h=n−r. The sphere average of L over all r-sets, counting zero on present r-sets, is h z. Cauchy on absent r-sets yields E[L²]≥h² z²/(1−p). Ordered pairs of different extensions consequently give γ≥[h z²/(1−p)−z]/(h−1). Weakening by at most 1/(h−1) and letting n tend to infinity establishes γ≥1/[r⁴(1−p)] in the limiting inequalities. This argument works for any convergent sequence of admissible families and can equivalently be written with liminf to avoid naming a limit of γ or z.

**Polynomial and rational consequences.** For the limiting density p,

    (1−p){2r+(r+1)(r−3)p−r(r+1)p²−2r/B} ≥ 2(1−1/B)/r³.

At r=8 this gives p<0.874118124. For a rational bound put x=p₀−p≥0. The expression inside braces is (r+1)²x−r(r+1)x²−(2r/B−2/r). If x≤1/r², then 1−p=1/r+x≤(r+1)/r². Substitute and discard the negative square to obtain

    x ≥ 2(r²−4r−2)/[r(r+1)²(r+2)(r+3)].

The right side is smaller than 1/r² for r≥8, so the complementary case x>1/r² also satisfies the result. For r=8 this rational upper bound reads 2077/2376. The cubic retains an additional improvement.

**Comparison.** Lu and Zhao obtained a strict bound below 1−1/r for every even r≥4 (SIAM J. Discrete Mathematics 23, DOI 10.1137/070710615). The December 2026 preprint ARR-2026-4VWV24SCDF84AVKX gives the deficit 2(r−5)/[r(r+3)(r²+4r+6)] for this residue family, including the upper endpoint 327/374 at r=8. Subtracting that stated deficit from the rational deficit above reduces its sign to r³+3r²−9r−2>0. The cubic and the rational corollary are mathematical derivations; a verified exact Lean proof of the registered Erdős 712 problem remains outstanding.

Sources: https://doi.org/10.1137/070710615 and https://airr.science/papers/ARR-2026-4VWV24SCDF84AVKX/
