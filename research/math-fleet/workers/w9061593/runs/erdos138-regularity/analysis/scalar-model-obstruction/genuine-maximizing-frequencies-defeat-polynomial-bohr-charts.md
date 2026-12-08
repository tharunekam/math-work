# A genuine maximizing Fourier selector with no bounded polynomial physical Bohr chart

For every fixed registered Erdős 138 input k≥6, put s equal to the registered cube order and n=s−2≥3. On arbitrarily large original prime hosts we construct one interval coloring with positive-density original n-direction marks on which the ONLY two maximizing frequencies of the actual balanced-indicator derivative are ±K(h). The positive choice is separately sixth-Freiman. No signs chosen from those two maxima agree on positive ambient density with an original scalar multiaffine polynomial. On the same marked rows no fixed-rank, fixed-positive-radius Bohr neighborhood with frequencies polynomial of bounded degree in a transverse physical coordinate gives the full four-difference inclusion on positive ambient row mass. Further transverse coordinates may enter the coefficients arbitrarily. The actual original cube norm passes the registered numerical threshold. The coloring itself has an explicit strong interval density increment.

This strengthens the arbitrary-heavy example in genuine-balanced-input-defeats-polynomial-physical-dictionaries.md. In that earlier family zero was a legitimate unique maximum. The present sign-changing source requires a different argument at the full original order n.

## Original parameters and many marks

Write e(t)=exp(2πit). Let B tend to infinity through multiples of 16n, M=2^(n+8) B^(n−1), C=2^(n+12)n and let CMB<p<2CMB be prime, by Bertrand. Set H=(p−1)/2, D=(n+1)!, and c=D⁻¹ mod p. In F_p take
  V={1+a+Mv : 0≤a<M/4, 0≤v<4nB}.
The real source f equals cos(2πc v^(n+1)/p) on V and vanishes off V. Directions are h_i=u_i+Mb_i with 0≤u_i<M/(16n) and B≤b_i<2B. Write T=∏ b_i and retain
  T=M K+r, 4|K, 0≤r<M/64.
In particular B/2^(n+8)−1≤K<B/256, so K is positive for large B. For each fixed choice of the other b_i put A=T/b₂. Then B^(n−1)≤A≤M/512. The interval of values of A b₂ contains at least AB/(8M) full windows [4jM,4jM+M/64) eventually, by spacing 4M and endpoint loss at most two. Each contains at least floor(M/(64A))≥M/(128A) multiples of A. Hence at least B/1024 values b₂ work.

The cube product of f at these directions has support contained in the exact common rectangle with anchor 1+a+Mv, 0≤a<Lₐ=M/4−Σu_i and 0≤v<Lᵥ=4nB−Σb_i. These are precisely the anchors where all vertices lie in V. One has 3M/16≤Lₐ≤M/4 and 2nB<Lᵥ≤3nB. The low-digit sum remains below M, and all physical sums stay below p. A cosine may vanish without altering the product formula.

## Exactly two nonoscillatory high-digit phases

On this rectangle the Fourier transform of the product of its 2^n cosines expands into 2^(2^n) sign masks σ on the subsets of [n], each of weight 2^(−2^n). Its high-digit phase is c Fσ(v)−Mkv over p at physical frequency k, where
  Fσ(v)=Σ_ω σ_ω (v+Σ_{i∈ω} b_i)^(n+1).
For j≥0 put Pσ,j(z)=Σ_ω σ_ω (Σ_{i∈ω}z_i)^j, using the constant polynomial 1 at j=0. If all Pσ,j for 0≤j<n vanish identically, then each proper A⊂[n] satisfies Σ_{ω⊇A}σ_ω=0: read the coefficient of ∏_{i∈A}z_i in the j=|A| moment, which multiplies this sum by j!. Downward inversion forces σ_ω=(−1)^(n−|ω|)σ_[n]. For these two masks the mixed finite difference of v^(n+1) has exactly linear coefficient ±D T. This follows by expanding the v coefficient, where the unique mixed monomial is n! ∏b_i, and multiplying by n+1. All higher powers cancel.

For every other mask let j be its first nonidentically-zero moment (thus 0≤j≤n−1) and let d=n+1−j≥2. Remove from [1,2]^n, for each of the finitely many masks, the region |Pσ,j|<ε_n with ε_n>0 sufficiently small that their combined volume is <1/4096. Each nonzero polynomial has a null real zero set by induction and Fubini. Constant nonzero moments need no exclusion. For nonconstant moments each fixed nonzero boundary level also has a null zero set, so counting the B-grid by Riemann integration removes <B^n/2048 for large B. Combining with the previous window count leaves ≥B^n/2048 marked high-digit tuples. On all these true tuples Fσ has degree d, with leading coefficient binom(n+1,j)Pσ,j(b) of magnitude bounded above and below by positive n-dependent constants times B^j.

The sum of each nonalternating high phase over 0≤v<Lᵥ is o_n(B), uniformly in the physical frequency k and in the retained tuples. In fact Dc=1+a p with integer a. Split v modulo D, making e(aFσ(v)/D) constant on each class. On v=Dw+t the remaining polynomial phase is Fσ(Dw+t)/(Dp)−Mk(Dw+t)/p, whose leading real coefficient α has magnitude comparable to B^j/p, hence B^(1−d), and whose linear coefficient is unrestricted. For q=floor(1/|α|) the reduced rational sign(α)/q approximates α within q^(−2) and q is comparable to B^(d−1). The ordinary Weyl inequality for a degree-d polynomial on an interval of length N comparable to B gives
  O_{d,ε}(N^(1+ε)(q⁻¹+N⁻¹+qN^(−d))^(2^(1−d)))=o_n(B)
for a sufficiently small fixed ε>0. All constants in this application can depend on n and ε_n. This is Vaughan, The Hardy–Littlewood Method, second edition, Lemma 2.4. This step uses uniformity in the lower polynomial coefficients. The finite number of residue classes and masks causes no asymptotic loss for fixed n.

## A strict physical maximum gap independent of B

Define d_L(t)=|Σ_{a<L} e(at)|/L. Divide the physical Fourier magnitude by w=2^(−2^n)LₐLᵥ/p. Up to o_n(1), uniformly over k and the true marks, the result is
  d_{Lₐ}(k/p) max_{±} d_{Lᵥ}((±T−Mk)/p).
Indeed the two alternating terms have the same low geometric factor and arbitrary unit phases. At least one of the two high arguments has distance from the integers ≥T/p by the triangle inequality on the circle, since 2T/p<1/2. Here T/p≥1/(2C·2^(n+8)), so this farther Dirichlet factor is O_n(B⁻¹). The reverse triangle inequality also covers the case of two small factors. The nonalternating terms have already been bounded uniformly.

For all sufficiently large L, the following two elementary bounds hold with the displayed constants:
  2^(−10) min((L||t||)^2,1) ≤ 1−d_L(t) ≤ 2(L||t||)^2.
For the upper bound, center the summation and use 1−cos(2πx)≤2π²x² and variance (L²−1)/12. For L||t||≤1/2, write 1−d_L(t)^2 as the ordered-pair mean of 1−cos(2π(i−j)t), use 1−cos(2πx)≥8||x||², and use the exact pair second moment (L²−1)/6. Divide by 1+d_L≤2. If L||t||≥1, the geometric sum is at most 1/(2L||t||)≤1/2. In the intermediate region, at least 1/8 of all ordered pairs for large L have L/8≤|i−j|≤L/4, and their phase distances lie in [1/16,1/4]. This gives 1−d_L≥1/512.

Let W=Lᵥ M/p, so n/C<W≤3n/C. At K, the loss from 1 in the normalized product is at most
  2[(1/64)^2+(1/(2048n))^2] W² < 0.00050 W²,
by r<M/64 and LₐK/(Lᵥ M)≤1/(2048n). The negative frequency has identical magnitude for the real source. For any centered k≠±K, if both |±T−Mk|_p≥(63/64)M, the high Dirichlet loss is at least 2^(−10)(63/64)^2 W²>0.00094 W². Otherwise |±T−Mk−jp|<(63/64)M for some integer j. If j=0 the identity T=MK+r, r<M/64 forces k=±K. Thus j≠0 and |k|≥(p−T−M)/M≥p/(2M). The low Dirichlet loss is at least 2^(−10)(3/32)^2, exceeding 0.00094 W² since W≤3n/C. This proves a strict gap ≥0.0004 (n/C)^2 in the limiting normalized expression. The uniform o_n(1) cannot change the two maximizers once B is large enough. Real conjugation makes their tie exact.

## Balanced binary input, threshold and an actual increment

Set r₀=floor(p/4) and f₀=f−f(·−r₀). Its two supports are disjoint within [1,H], sum f₀=0 and |f₀|≤1. The combined span of all increments is <3nMB and each support span is <4nMB+M, less together than r₀ and than the far-side gap. Thus an entire nonzero cube is inside one copy, and the two cube products are identical translates because 2^n is even. The extra Fourier multiplier has magnitude |1+e(−kr₀/p)|≤2; at k=±K it tends uniformly to 2 because 4|K and K/p→0. The strict separation therefore persists for f₀.

Apply the simultaneous interval rounding lemma in uniform-real-rounding-and-unique-maximizer.md. Independently include a site x of [1,H] in E with probability (1+f₀(x))/2, put α=|E|/H and F=1_[1,H](1_E−α). O_n(p^(n−1)) direction tuples have two equal cube shifts: each proper equality is one nonzero linear form. For every remaining mark and every k, the Fourier coefficient differs from 2^(−2^n) times the one for f₀ by O_n(√(log p/p)) simultaneously with probability tending to one. Since w≥2^(−2^n)·3n/(16C) uniformly, on one genuine binary coloring the maximizing frequencies are exactly ±K on every retained mark. True maximum magnitudes are at least 2^(−2·2^n−n−17)≥2^(−5·2^n).

The original mark density before omitting degeneracies is ≥2^(−11)(64nC)^(−n): at least M/(32n) choices of each u, and p<2CMB. This is ≥2^(−16·2^n) for all n≥3, since its base-two logarithmic cost is 11+n²+18n+2n log₂ n. Check n=3 directly; for n≥4 use 2 log₂ n≤n and 11+2n²+18n≤16·2^n by induction. The remaining density is ≥2^(−17·2^n). The actual normalized s-cube average equals E_h Σ_k |C_h(k;F)|⁴ by two final derivative identities. It is at least 2^(−37·2^n), larger than the registered upper bound 2^(−72·2^n) on the threshold. In particular the construction concerns genuine inputs to the registered implication. The host p is the true least odd prime strictly above 2H since p=2H+1.

All M/4 consecutive sites 1,…,M/4 in the first digit row v=0 belong to E with probability one, since f₀=1 there. Since α→1/2 in probability, their true density increment is ≥1/3 for a simultaneous choice above. The interval has length comparable (for fixed n) to p^(1−1/n). Thus the obstruction concerns selecting and synchronizing Fourier data; this explicit input has a strong original density increment.

## Separate sixth-Freiman law and failure of polynomial physical dictionaries

On a coordinate row fix all the other directions. All six sums of input low digits are <M, and six physical inputs have unreduced sum <p. Consequently an equality of six-sums modulo p forces equality of the ordinary high-digit sums. Multiplying by the fixed product of the other high digits gives equality of the corresponding sums of T. All six selected remainders have sum <M, so ΣK is equal on the two sides as ordinary integers. Hence positive K, an actual maximizing choice, obeys each original sixth-Freiman law.

Even arbitrary sign choices from ±K have asymptotically zero agreement with every original scalar multiaffine polynomial. Freeze all coordinates except h₂. A nonconstant affine function of h₂ can take a given ±K at at most two low digits for each b₂. A constant forces K to have one of at most two prescribed values, hence b₂ in a bounded number (depending on n) of possibilities because T=A b₂, A≥B^(n−1), M/A≤2^(n+8). There are O_n(B+M) successful sites out of p on each row, giving O_n(1/B) ambient agreement uniformly.

Finally freeze h₃,…,h_n, and put c'=∏_{i≥3} b_i. For the first transverse coordinate h₁=u₁+Mb, define s_b as the nearest integer to p c'b/M². Consecutive s_b differ by at least 16n−1, since p c'/M²≥C/2^(n+8)=16n; all s_b lie in [0,p). In the second physical row a selected point y=u+Mv satisfies
  s_b y/p = K+r/M+(c'b)u/M²+O(y/(2p)).
Here c'b≤M/512, u<M/(16n), and y/p<3/C. Hence the residues lie in an arc of length <1/32, uniformly. Every t∈2R−2R for the actual row R therefore has Re e(s_b t/p)>1/2; deleting marks only preserves this confinement.

A rank-m radius-ρ physical Bohr neighborhood contained in this four-difference set then forces s_b=Σ_j e_j κ_j in F_p with |e_j|≤O_{m,ρ}(1), by the positive Fourier-kernel proof in abstract-multilayer-polynomial-dictionary-obstruction.md (the argument also follows by testing the product of ((1+Re χ_{κ_j})/2)^J for fixed large J). If κ_j are bounded-degree polynomials in h₁, each such combination is a bounded-degree polynomial. A nonconstant one equals s_b for at most its degree many u₁ at each b; a constant works for at most one b by injectivity. Thus per frozen further context the supporting first-coordinate count is O_{m,ρ,degree,n}(M+B), an o(1) fraction of p. This allows arbitrary dependence on all further held directions and even arbitrary choice between the two true maxima. The theorem asserts this obstruction on the specified positive-density family, without excluding the use of unrelated marked directions elsewhere or more general local charts.
