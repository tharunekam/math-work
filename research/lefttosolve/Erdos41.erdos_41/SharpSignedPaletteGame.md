# An exact minimax theorem for positive signed-gap tests

Let A be an infinite ordinary B₃ set of nonnegative integers. Thus two triples of its elements, with repetition allowed, have the same sum only if their multisets agree. Write D for its positive differences. For a nonempty finite set of positive anchors T ⊂ A and any t>0, put H(t)={a∈T : a+t∈D}. A positive palette is a finite set P of distinct positive integers. Write e_P(a)=|{t∈P : a∈H(t)}|.

## The available supports

Every H(t) has size at most two. A representation a+t=h−v gives t=h−v−a, with h distinct from v and a. For any other representation t=h′−v′−a′, B₃ gives the multiset equality [h,v′,a′]=[h′,v,a]. The occurrence h on the left can only match h′ on the right since h>v,a. Cancel h to obtain {v′,a′}={v,a}, as multisets. In particular these positive labels have a canonical high site and unordered low pair.

Conversely, choose any u,v∈T, allowing u=v. For every h∈A with h>u+v the label t=h−u−v has H(t)={u,v}. To realize the empty support take u=v to be a site of A outside T. Infinitude makes every prescribed support available cofinally. Any finite list of supports can therefore be realized by distinct labels above any cutoff, even with an arbitrary prescribed minimum spacing.

## All integer histograms

For h≥1 the possible vectors (e_P(a) : a∈T) with |P|=h are precisely the nonnegative integer vectors r satisfying

    max r_a ≤ h,       Σ r_a ≤ 2h.

Necessity follows by counting hits column by column. Conversely, concatenate r_a copies of each anchor a in a fixed order. Deal these entries cyclically into h bins. As r_a≤h, each bin contains at most one copy of each particular anchor. As the total length is at most 2h, no bin gets more than two entries. Realize the resulting bins by distinct labels as above. Both constraints remain sufficient with a cutoff or spacing restriction.

Given positive weights w_a, the threshold min_a w_a e_P(a)≥τ is feasible if and only if every ceil(τ/w_a) is at most h and their sum is at most 2h (τ≥0). This includes exact cubic tests by using the least integer r with M³ a r³≥h³, avoiding real-root rounding.

## Minimax value and dual certificate

Allow a probability distribution μ on any finite positive palette, with p_a=Pr_μ(a∈H(t)). Then

    max_μ min_{a∈T} w_a p_a = min( min_{a∈T} w_a, 2 / Σ_{a∈T} (1/w_a) ).

Indeed p_a≤1 and Σp_a≤2. Write V for the right side. To realize p_a=V/w_a exactly, concatenate half-open intervals of those lengths on [0,2), and reduce modulo one. Each interval has length at most one, so it hits a random point of [0,1) at most once, outside a finite null set. Total length at most two implies that at most two intervals cover the point. There are only finitely many resulting support patterns. Realize each by an arbitrarily late positive label, and allocate its probability by the length of the set of points giving that support. The dual optimal anchor distribution assigns probability proportional to 1/w_a when the harmonic bound is active; its expected weighted hit is ≤2/Σ(1/w_a) in every column. A point mass at an anchor of minimum weight gives the other upper bound.

For a uniform law on h distinct labels the attainable values are the exact integer thresholds above divided by h. The supremum over h is V by taking r_a=floor(hV/w_a) and letting h grow. For signed labels one can discard the forced columns with −t∈A. The nonnative columns still have size at most two by SignedFullGapSlices.nonnative; positive columns alone already attain the full value.

## Equivalence with the original counting problem

Write m(X)=|A∩[1,X]|. The following statements are equivalent.

1. liminf as X→∞ of m(X)/X^(1/3) is positive.
2. For every positive integer M there are positive integers L,n such that, for every integer s≥n and every nonempty finite positive palette P, some a∈A∩(s³,Ls³] satisfies M³ a e_P(a)³<|P|³.
3. Statement 2 holds for M=1.

For 1⇒2, choose c,C>0 with c X^(1/3)≤m(X)≤C X^(1/3) at all large integers X. The upper estimate is unconditional: the multisets of size three from the m sites have distinct sums in [3,3X], giving m³/6≤3X. Fix an integer b≥2 with cb−C≥1. For each i≥0, the annulus ((sb^i)³,(sb^(i+1))³] then contains at least sb^i sites, each with a^(−1/3)≥1/(sb^(i+1)). For k>2bM these k successive annuli contribute more than 2M to Σ a^(−1/3). Take L=b^(3k). The minimax value with w_a=a^(1/3) is strictly below 1/M and furnishes the strict inequality for every uniform finite palette.

For 3⇒1, fix large s and take T=A∩(s³,Ls³]. Statement 3 guarantees T is nonempty. Group its N anchors into h=ceil(N/2) pairs or singletons, and realize the groups by h distinct positive labels. Every anchor has score e_P(a)=1. Thus s³<a<h³ for at least one anchor, forcing h≥s+1, or N≥2s+1. In particular m(Ls³)≥2s+1 for every large s. Given X, take s=floor((X/L)^(1/3)) to deduce liminf m(X)/X^(1/3)≥2/L^(1/3)>0. Implication 2⇒3 is immediate.

Equivalently the original zero liminf holds exactly when for every L,n≥1 there exist s≥n and a finite nonempty set of positive labels P such that every a∈A∩(s³,Ls³] satisfies a e_P(a)³≥|P|³. This characterization remains valid when some annuli are empty. The freely spaced labels in this equivalence are important: a contiguous window couples its columns and may have a smaller attainable family.

## Computation and proof status

The companion checkers/verify_signed_palette_minimax.mjs independently compares dynamic programming on all one- and two-anchor masks, the two histogram inequalities, and explicit round-robin realizations for all 15,024 histograms with up to five anchors and five labels. It checks every column and each of the 10,153 native positive differences in a concrete 143-site B₃ construction with T={1,8,27,64,125}. The 137 distinct labels use all 274 available hits with scores (120,60,40,30,24). The exact weighted optimum divided by 137 is 120/137 for w_a=a^(1/3). The large sites each exceed three times the previous maximum: equality of two triple sums forces equal multiplicity of that site, and the shorter equality reduces to B₃ by padding. This proves preservation inductively from the independently checked five-site seed. The finite algorithms give executable checks of examples. The support, minimax and equivalence arguments above are paper proofs. The original zero-liminf assertion remains open.
