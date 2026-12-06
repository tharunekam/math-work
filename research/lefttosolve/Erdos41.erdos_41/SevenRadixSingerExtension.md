# Infinite ordinary B₃ extensions with upper limit 7^(−1/3)

Every finite B₃ set F⊆ℕ is contained in an infinite ordinary B₃ set A with
$$
\limsup_{H\to\infty}\frac{a(H)}{H^{1/3}}=7^{-1/3},\qquad
\liminf_{H\to\infty}\frac{a(H)}{H^{1/3}}=0.
$$
Every prescribed upper limit 0<c≤7^(−1/3) is obtained by thinning the fresh blocks. The endpoint is approximately 0.5227579586. Wang and Yang's revised *Infinite Generalized Sidon Sets with a Negative Answer to a Problem of Szemerédi*, arXiv:2611.01871v2, gives the range up to 3^(−2/3)≈0.480750 for h=3; their first version gave 1/3. The construction below increases the former endpoint using projective and scalar digits. It does not resolve Erdős 41, since these rows have zero lower limit.

## One extension, with exact integer separation

Let S be the current finite ordinary B₃ row, let M≥1 exceed or equal its maximum, and choose a large prime power q. Put R=q²+q+1, V=(q−1)R, and choose a generator θ of the multiplicative group of the field of q³ elements. For each a∈𝔽_q, let s_a∈[0,V) satisfy θ^(s_a)=θ+a. Split s_a=p_a+R ℓ_a with 0≤p_a<R and 0≤ℓ_a≤q−2.

Two elementary uniqueness properties are needed. First, equal sums of three s_a modulo V give equal products of three linear factors at θ. The leading degree-three terms cancel, so a polynomial of degree at most two vanishes at θ. Its minimal degree is three, and the monic products are identical. This is the usual Bose–Chowla construction, e.g. M. B. Nathanson, *The Bose-Chowla argument for Sidon sets*, Theorem 1, https://www.theoryofnumbers.com/melnathanson/pdfs/nath2022-198.pdf .

Second, the q+1 residues P={0}∪{p_a:a∈𝔽_q} form a Sidon set modulo R, including repeated sites. Reduction modulo R corresponds to passing to the quotient of the multiplicative group by 𝔽_q*. The extra residue zero represents the constant polynomial 1, distinct from the images of all θ+a. An equality of projective pair products says that two monic products of at most two linear factors agree at θ up to a nonzero scalar. Their degrees are at most two, so they are identical polynomials up to that scalar. Their degrees match, the monic property forces the scalar to be one, and their positive-degree factors match. In particular p_a∈[1,R−1] are all distinct.

Now take the **integer** tag and radix
$$
T=2q+3M+1,\qquad B=2T+3q+3M+1=7q+9M+3.
$$
Adjoin any desired subset of the q integers X_a=Bp_a+T+ℓ_a. Every new site exceeds M, and T+ℓ_a<B. Consider an equality of ordinary triple sums containing r new summands on the left and s on the right. The old summands contribute only to the low integer sum.

* If 1≤r−s≤2, the difference of the low sums is (r−s)T plus the difference of fresh scalar digits and old vertices. It exceeds or equals T−2(q−2)−3M>0, and is at most 2T+3(q−2)+3M<B. It cannot be divisible by B. Reverse sides for the opposite sign.
* If r−s=3, every left vertex is new while all right vertices are old. Every new vertex exceeds M, so equality is impossible.
* For r=s the tag cancels, and the absolute difference of the low sums is at most 3(q−2)+3M<B. Equality therefore forces high sums and low sums separately equal. For r=0 use B₃ of S; for r=1 or 2 the projective Sidon property pins the fresh multiset (pad with the zero projective point if needed). After cancellation the equal-length old multisets agree by B₃, padding with fixed old vertices when necessary. For r=3 equality of the p and ℓ sums implies equality of the s sums, and Bose–Chowla pins the fresh multiset.

Thus the entire extension is ordinary B₃. The low sums themselves need not lie in one radix cell. It is the strict comparison of low-sum *differences* for adjacent counts and for counts differing by two that permits a radix asymptotic to 7q.

## All physical scales of the block

The projective system P has exactly R−1 ordered nonzero differences: all are distinct by Sidon and hence they cover the nonzero residues modulo R once. Consequently, for any nontrivial additive character χ of ℤ/R,
$$
\left|\sum_{p\in P}\chi(p)\right|^2= (q+1)+\sum_{d\ne0}\chi(d)=q.
$$
The normalized measures of p_a/R converge weakly to uniform measure on [0,1] as q→∞: the Fourier coefficients at each fixed nonzero frequency tend to zero, and interval endpoints have zero limiting mass. The cumulative discrepancy is uniform in the upper endpoint by a finite partition. Removing the point zero is negligible.

There is also a uniform estimate on small initial intervals without Fourier loss. If s of the projective labels lie in [0,L], their binom(s,2) positive integer differences are distinct and ≤L. Thus s≤1+√(2L). For X in the fresh block write t=X/(BR). At t→0, with X≥B because p_a≥1, the fresh ratio is at most
$$
\frac{1+\sqrt{2X/B}}{X^{1/3}}\le B^{-1/3}+O(t^{1/6}),
$$
using R/B²=O(1). For t bounded away from zero, the number through X is at most q(t+o(1)) uniformly, since X_a≥Bp_a. The fresh ratio there is at most (7^(−1/3)+o(1))t^(2/3) when M=o(q). The whole block is below BR, and at H=BR its q sites give the limiting endpoint 7^(−1/3).

Start from F (or one point for an empty prefix), choosing q at each outer stage arbitrarily large relative to the old maximum and old count m, in particular M/q→0 and m/B^(1/3)→0. The old ratio at every new-block site is then negligible. In the empty interval preceding each fresh block the ratio can only decrease, and immediately before the first new site it tends to zero. Outside these gaps the preceding uniform bounds give the matching upper limit. The union is ordinary B₃ by finite support.

For a prescribed 0<c≤7^(−1/3), retain a fraction α=7^(1/3)c by sorting the fresh sites and choosing ranks for which ⌊αi⌋ increases. Every initial segment of the block has α times its former count up to one, so the same estimates give upper limit exactly c and lower limit zero. Interspersing sufficiently remote diagonal-completion steps from PrescribedSignedDiagonalBasis.md also permits A+A−A=ℤ, taking their individual normalized counts to zero and preserving every existing prefix.
