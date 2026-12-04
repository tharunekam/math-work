# Independent review: a single angular coset

Source `../concurrent_review/one_coset_pin.md`, SHA-256 `55c5794869ea5333bc6eac6b1a4df20530d1b556b474374dc670266fa80239f1`.

Reviewer: root, independent of the author. The stated local bounds pass ordinary mathematical review. They apply only when a specified circle and a noncentral off-circle point exist. They do not force such a circle in an arbitrary point set.

For finite angular A, its finite difference-set stabilizer H is finite. Kneser's bound for finite subsets of an abelian group gives |A−A|≥(2t−1)h, where t occupied H-cosets have total capacity th. Since d<k, the upper bound 2d+1≤2k−1<2th and divisibility by h force equality. Substituting k=th−M gives h≥2M+2e−1. The parity formula for the number of positive old chords is correct for every symmetric finite angular set containing zero: an even number of differences includes the unique nonzero involution, otherwise all nonzero differences occur in inverse pairs.

There are at most two cosets on which the full regular-h-gon projection has repetitions, because the equation2α=2φ has at most two solutions in the quotient circle. If t=2 and both occupied cosets had this property, their classes differ by the order-two element. Their full difference set would be a subgroup of order2h, contradicting H as the exact stabilizer. Thus t≥2 supplies one coset with pairwise distinct spokes. Even allowing every missing sample site to lie in that coset, its old-spoke overlap has size at least e+floor(h/2).

For each difference coset, the explicit Laurent equation has an area-two Newton polygon and no torus-coset component, because its nonzero constant term survives when both exponents vary and otherwise one variable's extreme terms survive. The complex-coefficient Beukers–Smyth theorem supplies44 torsion pairs. Counting the two inverse old angular witnesses for each shared positive chord, except the possible diameter, gives2J−1≤44(2t−1) and hence J≤22(2t−1). The coset index is retained in this count; identical numeric root representatives from different indexed equations do not cause an undercount.

I checked the integer consequences: e+floor(h/2)≤44t−22 and h≥2e−1 imply e≤22t−11. Also k≥t(2e−1), giving (e+11)(2e−1)≤22k. The single-coset case uses the already reviewed grid-axis torsion argument and yields e≤12. These are exact inequalities, not approximate asymptotics.

For the three-fifths threshold,5k>3u and u≥(2t−1)h force t≤2. The single-coset case has e>d/5>12 at d≥132. The two-coset case gives d≥k+floor((k+1)/4)−66>(3d/2)−66.5; this contradicts d≥133. At d=132 the required k≥159 and h≥80 give d≥133 directly. Thus the stated strict-inequality negations imply5k≤6d+3, or5k≤6d for an antipodal sample, including the boundary d=132.

The published prerequisites are Kneser's theorem as stated in DeVos, Theorem1, https://arxiv.org/abs/1303.3539, and Beukers–Smyth Section4.1 as pinned in the previous independent circle review. This result is not a Lean checker verdict.
