# All multiplicatively stationary laws of the full positive gap spectrum

Index configurations by G=ℚ_{>0} under multiplication. At a positive integer scale t let η_t(q)=1 precisely when tq is a positive difference of the given integer row A. A stationary gap law is a limit of the empirical laws of η_t for uniform t in a multiplicative Følner sequence of finite subsets of ℕ; the limit may pass to a subsequence. All such laws are G-invariant by the Følner property, first for positive integer multipliers and then for their inverses.

The possible laws admit the following classification, with no physical diameter assumptions.

* For ordinary B₂, every G-invariant probability law on {0,1}^G occurs.
* For ordinary B₃, precisely the G-invariant probability laws supported on additively sum-free subsets of G occur.
* For B_h with h≥4, every limit is the point mass at the empty configuration.

At each of the first two orders a single infinite integer row realizes every law allowed at that order by changing the sampled Følner sequence. In both cases that universal row may lie in any specified host of lower density >1/2, with A(x)≫x^(1/(2h−1)) for h=2,3. This concerns sampling the unconditioned multiplicative translates of the full gap set; the rooted laws obtained by uniformly sampling internal gaps of a finite row have a different normalization. [RootedGapMultiplierLaws.md](RootedGapMultiplierLaws.md)

## Necessity at third and higher orders

Fix any rational additive triple α,β,γ=α+β. Multiply them by a common denominator to obtain positive integers b₁,b₂,b₃. For any real v>0, consider H={j≤M max b_i:vj∈D_A}. When A is B₃, the uniform Schur-removal argument in *MultiplicativeGapBanachDensity.md* deletes o(M) elements from H to leave it sum-free, uniformly in v. Thus at most o(M) integers a≤M have all three v a b_i in D_A: each such a must hit the deletion set at one of its three entries, and multiplication by any fixed b_i is injective. Apply this with v=t divided by the common denominator. Average over t in a Følner sequence. At each fixed a the translate distribution is unchanged asymptotically, so the limiting probability of seeing all of α,β,γ is bounded by o(M)/M. Send M to infinity and take the countable union over the rational triples. This proves support on the sum-free subshift. For h≥4 the progression estimate in the same source gives zero limiting probability of any one specified positive rational coordinate. Their countable union proves the whole configuration empty. [MultiplicativeGapBanachDensity.md](MultiplicativeGapBanachDensity.md)

## Programming positive and negative rational tests on one row

A finite pattern specifies disjoint finite sets of rational multipliers S (present) and K (absent). For h=3 permit every such pattern with S sum-free; for h=2 allow any S. Enumerate every allowed pattern infinitely often. The row will realize each pattern at arbitrarily large integer scales t, so that tS⊂D_A and tK∩D_A=∅. Keep all absence requirements in an increasing finite list of forbidden numerical positive gaps.

At a stage clear the denominators of S∪K and dilate the cleared pattern by an integer L larger than ten times every currently assigned site and every previous forbidden gap. Every positive or negative test is now integral and exceeds all old gap values. If the pattern is nonempty choose L also to make its smallest tested value arbitrarily large. Realize each distinct requested positive length Ls by one pair f_s,f_s+Ls. Take the f_s successively far beyond the entire old row, the largest test or veto, and the sum of all intended shifts. Each choice may be made in a host of lower density >1/2, since the translates enforcing both sites have positive lower density. Every numerical gap involving different tags, or involving an old site and a tag, then exceeds all current and previous finite vetoes. Within a tag the sole gap is its prescribed positive length. Add the negative lengths from the current pattern to the permanent veto list.

For B₃ the separated tag-count argument of *MultiplicativeGapBanachDensity.md* proves that these additions keep B₃: any unbalanced tag is too large, old differences cannot absorb a nonzero multiple of L, and ≤3 signed steps from the sum-free S cancel only as opposite equal pairs. For B₂ the same reasoning uses at most two signed steps, so distinct positive requested lengths suffice without any further condition. The empty positive or negative lists are allowed.

Between stages select the least new host integer greater than the previous ordinary greedy site that preserves B_h, is distinct, and creates no forbidden gap with any previously assigned site. With m assigned sites the intrinsic B_h exclusions number O_h(m^(2h−1)): after cancelling common occurrences of the new variable, a collision determines it from at most 2h−1 old sites with a coefficient from 1 to h. For a veto list of size v there are at most 2mv further exclusions. Delay each finite pattern stage until the greedy count is larger than the square of its cumulative number of all tagged sites and vetoes (and larger than the stage index). The forbidden sets for new greedy candidates grow under extension. At the j-th greedy choice the assigned row and veto costs therefore give O_h(j^(2h−1)) total excluded numbers, uniformly in the stage. Every earlier host member is selected or excluded. Positive lower host density gives x_j≪j^(2h−1), hence the promised lower count at every large cutoff. All stipulated absences survive subsequent stages.

## From finite tests to arbitrary invariant laws

Let μ be an allowed invariant law. Choose any base multiplicative Følner sequence E_n⊂ℕ, and enumerate the countably many cylinder events on configurations. Fix n. For a random configuration S of law μ, average the first n cylinder indicators over the translates seen from e∈E_n. For each indicator this random number has expectation its μ-probability by invariance. Average sufficiently many independent samples S_1,…,S_m to bring all n averages within 1/n of their expectations. Such a deterministic selection exists by bounded variance and the union bound. Take it inside the relevant full-measure subshift.

The observations in each sample involve only finitely many coordinates G_n=⋃_(e∈E_n) e C, where C is the union of the finitely many tested cylinder coordinates. Prescribe its entire finite positive/negative pattern to the constructed universal row, choosing separate scales t_i such that the sets t_i E_n are disjoint. This is possible since each pattern recurs at arbitrarily large integer scales. Then the empirical law on F_n=⋃_(i≤m) t_i E_n has exactly the selected cylinder frequencies within 1/n of the desired probabilities. For each fixed multiplier j,

    |jF_n△F_n|/|F_n| ≤ |jE_n△E_n|/|E_n|.

Thus F_n is Følner, and the empirical laws converge to μ, whether or not it is ergodic. All statements concern the same preconstructed row independent of μ. This proves sufficiency and completes the classification.

This full process description is consistent with a cubic counting obstruction but does not establish the unrestricted Erdős 41 statement.
