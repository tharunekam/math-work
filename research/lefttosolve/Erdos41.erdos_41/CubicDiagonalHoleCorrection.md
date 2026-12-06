# Optimal correction at sparse cubic scales for positive diagonal holes

For 0<λ≤1/8 and arbitrarily large n, there are integers H and infinite ordinary B₃ rows A with n=|A∩[0,H]|≥λH^(1/3) and
$$
|[0,H]\setminus J(A)|\le L(n)+\frac{n^3}{(\lfloor\log_2(1/\lambda)\rfloor-1)^2},
$$
where J(A)=2·A−A and L(n) is the sharp unrestricted n-site lower bound of SharpPositiveDiagonalHoles.md. In conjunction with that note's correction n³/[192⌈3log₂(24/λ)⌉²], this determines the order of the best uniform positive correction at prescribed cubic density as λ↓0. The examples at different scales need not belong to the same infinite row.

## Residue-preserving independent lifts

Fix an integer k≥1. For each sufficiently large prime power q put v=q³−1. The Bose–Chowla theorem supplies q distinct residues in ℤ/vℤ with unique unordered three-term sums, including repeated terms. Assign n=kt of these residues to k bands, t=2⌊q/(2k)⌋ per band. Designate half the sites of each band left and half right. Set H=8^k v. For site i in band j=0,…,k−1, define its radius independently as
$$
r_i=U_i v+z_i,\qquad U_i\text{ uniform on }\{8^j,\ldots,2\cdot8^j-1\}.
$$
If assigned residue is a_i and side is left, use z_i=a_i mod v and x_i=r_i. If its side is right, use z_i=−a_i mod v and x_i=H−r_i. Always take representatives in [0,v). Then x_i≡a_i modulo v, so for **every** choice of the lifts the n sites already form an ordinary integer B₃ row. Every radius is below H/4. The input modular theorem is Theorem 1 of M. B. Nathanson, *The Bose-Chowla argument for Sidon sets*, Journal of Number Theory 238 (2022), https://www.theoryofnumbers.com/melnathanson/pdfs/nath2022-198.pdf .

Order by increasing radius, with arbitrary tie breaking. The sum of any three radii is below H. For a triple whose largest radius is larger than the sum of the other two, its number of interior signed outputs is exactly two minus the indicator that the two smallest radii have opposite sides. This follows from the three explicit mixed outputs in SharpPositiveDiagonalHoles.md and their reflected analogues. For a triple whose three radii satisfy the triangle inequality the same baseline can increase by at most one. For equal sides it can increase from two to three. For mixed sides there are at most two interior outputs, since the three radii sum to less than H (the output a+b+c−H is negative in the majority-left notation). Therefore the total number of distinct forced holes is at most
$$
L(n)+\sum_{i=0}^{n-1}\big(\lfloor i^2/4\rfloor-P_i Q_i\big)+T,
$$
where P_i,Q_i count prefix sides and T counts the triples of radii forming a triangle. Completed bands have zero side imbalance. At every step |P_i−Q_i|≤t, so the imbalance sum is at most nt²/4.

## The only close comparisons

A triangle of radii must have at least two vertices in its largest band j: the sum of two from lower bands is less than 4·8^(j−1)v<8^j v. Triples entirely in one band cost at most kt³/6. For two sites in band j and one in lower band ℓ, condition on the first upper radius and the lower radius. For a triangle the second upper radius must lie within the lower radius, which is less than 2·8^ℓ v, of the first upper one. In its equally spaced v-grid interval there are at most 4·8^ℓ+1≤5·8^ℓ admissible values out of 8^j. Thus
$$
\mathbb E T\le kt^3/6+\frac{t^3}{2}\sum_{j=0}^{k-1}\sum_{\ell<j}5\cdot8^{\ell-j}
\le (1/6+5/14)kt^3.
$$
At least one lifting has total holes ≤L(n)+(1/4+1/6+5/14)kt³<L(n)+n³/k². Here only existing proper off-diagonal labels are counted. Fill every other unused integer in [0,H] with the remote diagonal representation of PrescribedSignedDiagonalBasis.md. Subsequent extensions preserve every signed type in that window and add no prefix vertices. This realizes the bound for the full complement of the infinite diagonal set.

Finally n/H^(1/3) tends to 2^(−k) as q→∞. Choose k=⌊log₂(1/λ)⌋−1; then 2^(−k)≥2λ and the required lower cubic price holds for all large q. This exhibits finite critical windows of arbitrarily large size with the claimed correction. It imposes no global lower cubic growth on an infinite example.
