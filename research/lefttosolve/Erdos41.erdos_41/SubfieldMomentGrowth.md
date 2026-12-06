# Uniform lower growth and critical upper density in the same infinite generalized Sidon set

For each integer h ≥ 2 there is an infinite set A of nonnegative integers in which all unordered sums of h terms, with repetitions permitted, are distinct, such that

    A(X) ≫_h X^{2/(h²+2)}   for all sufficiently large X,
    limsup A(X)/X^{1/h} > 0,
    liminf log A(X)/log X = 2/(h²+2).

Here A(X) counts elements at most X. In particular the same B₃ set has positive critical upper density and lower logarithmic exponent exactly 2/11. Every finite nonempty B_h seed may be prescribed as an initial segment. The lower critical density of this construction vanishes. This is a construction under an upper-density condition and does not resolve Erdős 41.

## One finite extension

Let F ⊆ [0,R] be a finite nonempty B_h row with R=max(1,max F). Choose a prime p>h with R ≤ p², and use a fixed basis (1,η) for the quadratic extension of the prime field. For each parameter a=i+jη, take the two components of every power a^k in the ordinary representatives 0,…,p−1. Write these as c_k and e_k, respectively. Set b=hp, U=b², T=(h+1)(U+R), L=(h+1)(T+U+R). The low payload for a is c_h+b e_h, which lies in [0,U). Form a high base-b integer H(a) with these 2h−2 digits in order from least to most significant:

    c₂,…,c_{h−1}, i, e₂,…,e_{h−1}, j.

The lists for powers 2 through h−1 are empty when h=2. The new integer is x(a)=T+c_h+b e_h+L H(a). Every x(a) exceeds R. The parameter is recovered from the distinguished digits i,j, so there are p² distinct new integers.

Consider an equality of h-term sums. The low contribution modulo L has ordinary integer value below L. When a side contains r fresh sites its low contribution lies in [rT,rT+h·max(R,U)]; the intervals are disjoint. Both sides therefore contain the same r. All high digits are carry-free in the high equality since h(p−1)<b. They determine equal first through (h−1)-st power sums of the r fresh field parameters. If 1≤r<h, Newton's identities using the first r power sums recover exactly the same multiset of parameters on both sides, including any zero parameters. The remaining old terms are unique by padding both sides with the same element of F. The same old-term argument covers r=0. If r=h, subtract hT from the low equality. Carry-freeness in base b gives both components of the h-th field power sum. Newton's identities now recover all h parameters. Thus the entire extended set is B_h.

The low marker separates different numbers of fresh terms even when the old terms are arbitrarily distributed. The distinctive quantitative feature here is the order of the high digits relative to the subfield. For related independent low-marker encodings see the w48 Singer chart work. Wang and Yang's finite-field constructions give critical upper densities for infinite B_h sets. [Wang and Yang, arXiv 2611.01871](https://arxiv.org/abs/2611.01871)

## Sizes at every intermediate height

Choose p with sqrt(R) ≤ p ≤ 3 sqrt(R), once R is large, by Bertrand's postulate. For a first small seed choose any sufficiently large prime and then apply this choice. All constants below depend only on h. Then L is comparable to p². The leading j digit ensures the new maximum R′ is comparable to p^{2h}; for the lower bound take j=p−1, for the upper bound all 2h−2 high digits are below b. There are at least p² sites at height R′, giving a positive critical upper density along successive endpoints. The universal counting bound binomial(|F|+h−1,h) ≤ hR+1 gives |F| ≪ R^{1/h} at every endpoint. From the second extension onward the previous dense endpoint also gives |F| ≫ R^{1/h}. Thus |F| is comparable to p^{2/h} when constructing the next stage.

For j=0, all the exterior digits vanish and x(i) ≤ C p^h(i+1) for an h-dependent C, even though the sites themselves need not be increasing in i. All p subfield sites occur below C p^{h+1}. For arbitrary i,j, x(i+jη) ≤ C p^{2h−1}(j+1). In particular at least tp sites occur below C p^{2h−1}t for 1≤t≤p. Increase C if necessary to cover the common endpoint.

Let γ=2/(h²+2). Up to a constant multiple of p^{h+2/h}, the old row gives A(X) ≫ p^{2/h} ≫ X^γ. From there to C p^{h+1}, the subfield estimate gives A(X) ≫ X/p^h, as long as X ≥ 2C p^h. Since X^{1−γ} ≥ c p^h in this range, this again gives A(X) ≫ X^γ. Up to C p^{2h−1}, the completed subfield gives A(X) ≥ p, enough since γ ≤ 1/(2h−1), equivalent to (h−2)² ≥ 0. From C p^{2h−1} to the full endpoint, the exterior rows give A(X) ≫ X/p^{2h−2}, which suffices even for the exponent 1/(2h−1). Rounding t down and a bounded multiplicative enlargement of a transition height change only the constants. For h=2 the two middle transition heights coincide, and the same inequalities hold. The intervals from consecutive endpoints cover all sufficiently large X.

Finally take X=floor(p^{h+2/h}) inside a stage. For h>2 the j digit costs at least L b^{2h−3} ≫ p^{2h−1}, forcing j=0. The i digit costs at least L b^{h−2} i ≫ p^h i, so at most O(p^{2/h}) fresh sites lie below X. For h=2 the inequality for j gives j=O(1) and there are O(p)=O(p^{2/h}) fresh sites. Later stages start strictly above the current endpoint. The count at these intermediate X is therefore O(p^{2/h}) even in the infinite union. This proves equality in the lower logarithmic exponent and also forces liminf A(X)/X^{1/h}=0 since γ<1/h.
