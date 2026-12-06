# Quantitative partial-fiber slack in the image-degree bound

Continue EQUALITY_CLASSIFICATION.md. Let Δ_s=deg(s)−(a+b−r_s−1)≥0, where r_s is the representation count. The exact identity is 2E=n(a+b−1)−ab+Σ_s Δ_s.

Fix a common nonzero difference h. As before work in K=W/<h>, with C,D the full cosets of A,B and P,Q their singleton cosets. For each c∈C,d∈D define

    L(c,d) =
      2 | (P+c) \ ((D+d) ∪ (Q+d)) |
      + 2 | (Q+d) \ ((C+c) ∪ (P+c)) |
      + | (P+c) ∩ (Q+d) |.

The backslash here denotes set difference. Write T=C+D, and for t∈T let M(t)=max_{c+d=t} L(c,d).

## Theorem

If s is either lift of t, then

    Δ_s+Δ_(s+h) ≥ M(t).
    Σ_s Δ_s ≥ Σ_{t∈T} M(t).

There is also a simple averaged version. Let

    bad_A = #{(p,c,d)∈P×C×D : p+c+d ∉ D},
    bad_B = #{(q,c,d)∈Q×C×D : q+c+d ∉ C}.

Then

    Σ_s Δ_s ≥ max(bad_A,bad_B) / min(|C|,|D|).

The right hand side may be rounded up to the next integer. The two bad counts are exactly deficits of translation invariance, e.g. bad_A=Σ_{p,c} (|D|−|D∩(D+p+c)|). Thus the sharp probability formula now has explicit additional suppression beyond the base bound in terms of the partial-coset profiles.

## Proof

For c∈C,d∈D choose lifts a∈A,b∈B and put s=a+b. Consider U=(A+a)∪(B+b), the translated represented neighborhood including the center. Its size is |A|+|B|−r_s, independently of the chosen representation. Because a+h and b+h are in the projections, the image graph's translated closed neighborhood at s contains U∪(U+h). The number of extra vertices in that union over U is the number of singleton h-cosets of U. Consequently Δ_s is at least that singleton count.

At the other lift s+h use (a,b+h). Its corresponding U' is (A+a)∪(B+b+h). The full-coset sets of the two summands are C+c and D+d, independent of the lift choices. Their singleton-coset sets are P+c and Q+d. Passing from U to U' flips the single occupied point of the second summand in each of its singleton cosets.

An orbit occupied only by a singleton of the first summand contributes one singleton to U and one to U'; the same holds for the second summand. An orbit occupied by singletons of both contributes one singleton in exactly one of U and U': the two occupied points coincide in one choice and differ in the other. Any orbit occupied by a full coset of either summand contributes zero. Empty orbits contribute zero. Summing gives precisely L(c,d). This proves Δ_s+Δ_(s+h)≥L(c,d) for each pair c,d with sum t, hence the maximum bound.

For the averaged bound, each L(c,d) is at least |(P+c)\(D+d)|, and also at least |(Q+d)\(C+c)|. Summing over all c,d gives at least each of bad_A and bad_B. Each t has at most min(|C|,|D|) representations. Therefore Σ_t M(t)≥Σ_{c,d} L(c,d)/min(|C|,|D|)≥max(bad_A,bad_B)/min(|C|,|D|). QED.

The equality theorem is recovered: if Σ_s Δ_s=0 then both bad counts vanish for every common difference h, yielding P+C⊆Stab(D) and Q+D⊆Stab(C), exactly the structural conditions in EQUALITY_CLASSIFICATION.md.

## Research boundary

The inequality is fully deterministic, works for arbitrary finite A,B, and involves no old template choices. Its use in a dimension-raising argument still requires counting surviving internally compatible pairs and controlling their additive structure, or selecting nonuniform graph orbits. This does not establish the unbounded Ramsey ratio.

Independent direct graph audit: {"cases":13500,"commonDirections":57408,"nonzeroBound":54410,"exactSlack":18379,"strictPositiveBound":54410,"quotientPairs":509960}. It computes every image neighborhood and its actual Δ_s, then checks the local bound for each common direction and quotient representation. Analytic proof only; no stock root checker or original credit claimed.
