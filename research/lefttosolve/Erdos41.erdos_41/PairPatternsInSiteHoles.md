# Forced three-pair patterns persist deep inside gaps of the site set

Suppose an ordinary B₃ set A⊂ℕ has positive lower cubic counting density. In [the logarithmic three-pair theorem](CriticalThreePairPatterns.md), the pair labels can be required to avoid a large neighborhood of **every** site of A, including sites beyond the finite shells used to build the patterns.

Put y=H/s→∞ and K=floor(H y^γ) for any fixed 0<γ<1/3. Keep only translations for which every pair label p among t,t+su,t+sv satisfies

    |p−a|>K       for every a∈A,
    p−a∉s[−K,K]  for every a∈A.

The second interval uses integer multipliers. The sum of the maximum site-disjoint matching sizes over 0<u<v<H is still at least c_(α,γ) H² log y. Thus rich patterns can occur in actual physical gaps of radius much larger than H, and in stride-s gaps of radius much larger than Hs. In particular at s=1 any fixed γ<1/3 gives holes of order H^(1+γ) around all three sites of the pair-sum pattern. All the site-support and direct-sum conclusions about the underlying six sites and about disjoint translations continue to hold.

## A finite signed exclusion with no cost per shell

Let F⊂ℤ be any finite set. Among all distinct labels p=a+b with a,b∈A and a,b outside F, at most |F| can have p−z∈F for a site z of A. Pick a witness z for each such p. It differs from a and b, since otherwise p−z would be the other endpoint, which is outside F. Equal assigned differences a+b−z=c+d−w give a+b+w=c+d+z. Multiset equality puts z on the left. Since z differs from a,b it equals w, so the pair labels agree. Thus the map into F is injective, over all pair labels at once. The [signed palette bound](ProperPairShadow.lean) proves the finite injection and cardinal inequality.

For the advertised holes take F=[−K,K]∪s[−K,K], so |F|≤4K+2 and max F≤Ks. In the annular proof take X≥2Ks and use site pairs internal to (X,LX] as before. These pair endpoints are outside F. Consequently even after discarding all the labels meeting either type of site neighborhood, the total discarded mass over every shell combined is at most 4K+2. In any shell with X≥C_α K^(3/2) this costs less than half the available c_α X^(2/3) pairs. The heavy-cell matching proof applies verbatim to the survivors, with its constants adjusted.

The upper endpoint c₀ H² for the shell origins remains the same up to a smaller fixed positive constant. We have

    Ks ≤ H²/y^(1−γ),
    K^(3/2) ≤ H²/y^((1−3γ)/2),

using y≤H. Thus the interval between max(2Ks,C_α K^(3/2)) and c₀ H² still contains a positive multiple of log y geometric shells, each furnishing order H² records. Deleting any fixed fraction less than one of these eligible shells changes only the constant. The proof also allows any other signed palette F with max F<X and cardinality sufficiently small compared with X^(2/3) on the retained shells.

The finite exclusion uses all of A as possible witnesses. It does not assume that A is uniformly spread within any one shell, or that the pair sums have a limiting continuous density. A bound on average noncanonical three-pair recurrence even just inside these deep holes would suffice to settle the original conjecture; such a bound for every B₃ set is still missing.
