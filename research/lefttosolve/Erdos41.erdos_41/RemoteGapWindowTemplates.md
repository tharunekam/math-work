# Exact positive double hits and finite exceptions to translated gap templates

Let A be an ordinary B₃ subset of the nonnegative integers, D its positive differences, T⊂A finite, and W⊂ℤ finite and nonempty. Assume |T|≥2, otherwise there are no double columns. For integer q with q+min W>0 consider the matrix

    M_q(a,p)=1_D(q+a+p),   a∈T, p∈W.

Write X=T+W, U={a+b : a,b∈T, a<b} and S=U+W. A restricted pair sum in U determines its pair uniquely, by the Sidon property inherited from B₃. Set f(s)=|U∩(s−W)|. The sum of all f(s) is |U||W|.

## Exact formula at every center

The number B(q) of p-columns with two hits has the identity

    B(q) = Σ_{p∈W} Σ_{u∈U} 1_A(q+p+u)
         = Σ_{s∈S} f(s) 1_A(q+s).

For a positive t=q+p each column has at most two hits. More precisely, any a∈T with a+t=h−v for h,v∈A gives t=h−v−a, with h>v,a. Comparing any two such representations by B₃ forces the same high site and the same unordered pair of low sites. Thus distinct anchors a,b give a double exactly when h=t+a+b belongs to A. Conversely h∈A gives native gaps h−a and h−b, and both are positive. The same reasoning shows that at most one u contributes to a fixed column. This proves the exact identity, including at centers with multiple witnessing high sites. The rectangle of positive labels in this formula never includes forced native columns t∈−A.

There is a finite global cross-term bound, even for infinite A:

    Σ_{q: q+min W>0} [B(q)² − Σ_s f(s)² 1_A(q+s)]
        ≤ (Σ_s f(s))² − Σ_s f(s)².

Expanding the nonnegative cross terms reduces this to Σ_q 1_A(q+s)1_A(q+s′)≤1 for s≠s′. Each such occurrence would give the same directed nonzero difference s′−s twice in a Sidon set. In particular, at most binom(|S|,2) admissible centers can have two distinct witnessing high sites. Off this finite set, a positive B(q) equals one of the individual f(s).

## The entire incidence matrix outside finitely many centers

Define a template M^s(a,p)=1_A(s−a−p), extending the indicator by zero on negative integers. Outside at most

    2 Σ_{s∈S} |{x∈X : s−x∉A}| ≤ 2|S||X|

admissible q, either B(q)=0, or M_q=M^s for a witnessing s∈S with q+s∈A. In fact this conclusion holds for every such witnessing s. To see it, fix h=q+s∈A. Every template hit with low site s−x∈A is a true native gap h−(s−x)=q+x>0. A false positive would require h+x−s∈D with s−x outside A. For any fixed signed δ=x−s with −δ∉A, at most two sites h∈A have h+δ∈D. Indeed write δ=g−v−h with g,v∈A and g>v. Also g≠h since otherwise −δ=v∈A. Given another such representation of δ, B₃ forces the same g by matching it in the two triples, and after cancellation the unordered pair {v,h} is fixed. Hence at most two exceptional h, or q, occur per (s,x). This proves the bound. These exceptions count wrong entries of the entire translated pattern; they may occur even when the number of double columns happens to match the template.

Every s∈S witnesses a double in its own template: choose p∈W and distinct a,b∈T with s=a+b+p. Both s−a−p=b and s−b−p=a are sites. When A is infinite, q=h−s visits arbitrarily high centers as h runs through A. Excluding the finitely many exceptional centers just bounded realizes the full template there. Thus

    limsup_{q→∞} B(q) = max_{s∈S} |U∩(s−W)|.

Alternatively this scalar formula follows immediately from the exact double-hit convolution and its finite cross-term bound. It gives the exact number of possible recurrent double columns, with no global density assumption. The upper bound for total hits at all other sufficiently large centers is |W|+min(|W|,binom(|T|,2)): each column contributes at most one ordinary hit plus one double-hit correction.

For example, fix L, put R=m³, take W=[1,R] and T=A∩(R,LR]. Triple packing gives |T|³≤18LR. Consequently, for each fixed m and all sufficiently distant translates q, the *total* anchored hits are ≤R+O_L(m²). The quantifiers permit q to depend on A,L,m. The explicit bounds above control the number of exceptional q and give no bound on their largest location. The original zero-liminf assertion remains open.

The coordinatewise limiting dichotomy, between translates of −A and sets avoiding old distances, appears in OldGapTranslationLimits.md. The exact finite double-count convolution, finite cross budget, finite template exception count and extremal limsup above quantify the positive-anchor matrix at finite centers. SharpSignedPaletteGame.md concerns a separately chosen finite set of labels, where all histogram constraints are attained. Here one common translation is applied to the fixed shape W.

The independent checkers/verify_remote_gap_templates.mjs evaluates the actual difference table on three finite B₃ rows, with two anchor choices and four shapes per row. It recomputes all unordered triple sums, each matrix entry, shifted indicator templates, the signed exception fibers, cross bounds and all positive double-hit centers. Across these 24 cases it checked 13,831 centers with a double, found genuine wrong-template centers, and attained the per-(s,x) exception cap two. The finite data and executable supplement the proof and do not constitute a Lean replay.
