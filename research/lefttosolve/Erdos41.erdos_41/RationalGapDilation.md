# How often a full positive gap spectrum can agree with a rational dilation

Let A be an infinite ordinary B₃ set of natural numbers, D its full positive gap spectrum, P(R)=|A∩[0,R]|. For relatively prime positive integers s>r define

    M(R)=|{d∈D∩[1,R] : rd∉sD}|,       q=s/r.

Linear error already classifies the entire row. If liminf M(R)/P(R)<∞, then r=1 and there is an integer t for which A is a finite set together with a finite union of complete forward rays under x↦sx+t. If m is the number of infinite rays, P(R)=(m/log s)log R+O(1). Conversely any such ordinary B₃ set has linear error. In particular M(R)/P(R) tends to infinity on every infinite B₃ row whenever the reduced denominator r exceeds one.

Subquadratic error M(R)=o(P(R)²) implies P(R)=R^o(1), hence the original Erdős 41 normalized counting liminf equals zero. There is also a logarithmic floor,

    liminf M(R) log R / P(R)² ≥ log s   whenever M(R)=o(P(R)²).

On every infinite B₃ row, with no error restriction, the same lower bound holds for limsup. For relatively prime s>r with s≥3 the constant is sharp in the subquadratic class; see *RationalGapDilationBatches.md* for the noninteger construction. For (s,r)=(2,1), D and 2D are disjoint by B₃, so every positive gap is missing.

## Recovering the affine map

Apply *QuantizedGapSpectrumError.md* to rA against sA at cutoff rR. Its full one-sided discrepancy is precisely M(R) and its first counting function is P(R). In the linear subsequence case there is a single t with only k finite exceptional sites a∈A failing ra∈sA+t, and M(R)=kP(R)+O(1). In the subquadratic case the same containment holds with o(P(R)) exceptions through each cutoff. Write F(b)=(sb+t)/r and u(a)=(s−r)a+t, so u(F(b))=q u(b). Every nonexceptional a has a unique predecessor b∈A. For all large cutoffs, the predecessors of all sites through the cutoff lie below that same cutoff. At most one site has u(a)=0, giving a possible loop. All other components are simple paths under the injective affine map. Every predecessor path terminates or hits the unique fixed point, since the nonzero integer |u| strictly decreases on backward steps. By injectivity the fixed point cannot be reached from another vertex.

In the finite-defect case every nonconstant component starts at one of the finitely many unmatched sites. Otherwise it would have infinitely many predecessors of strictly decreasing positive integer |u|. Since A is infinite, at least one path must have infinitely many forward iterates a_j with r^j u(a_j)=s^j u(a_0). Coprimality forces r^j to divide the fixed nonzero integer u(a_0) for every j, so r=1. The finitely many finite components and possible fixed point give the exceptional finite set; the other paths are full forward rays. Their initial u must be positive for an infinite ray in the naturals. The site on a ray with initial a_0 is given by u(a_j)=s^j u(a_0); counting its exponents below R yields (log R)/(log s)+O(1). Conversely finite unions of complete rays and finitely many further sites have only finitely many missing affine predecessors, so the one-sided spectral quantization applies.

## Quantitative growth obstruction

If t₀=limsup M(R)/P(R)²<1/4, the sharp quadratic reconstruction theorem gives a fixed F and lower relative frequency at least f=(1+√(1−4t₀))/2 of sites possessing an F-predecessor. Let H(x) count sites with 0<u(a)≤x; this omits at most a fixed number. For any η>0 with η<f, eventually H(x/q)≥(f−η)H(x) by mapping the matched sites to their predecessors. Any bounded additive discrepancy from the finitely many u≤0 sites is absorbed by decreasing η. Iterating this down to a fixed large scale and sending η to zero proves

    limsup log P(R)/log R ≤ −log f / log q.

Thus every putative cubically dense row necessarily has limsup M(R)/P(R)² at least q^(−1/3)(1−q^(−1/3)) if 1<q≤8, and at least 1/4 if q≥8. Setting t₀=0 gives the stated subpolynomial growth. For s=2,r=1 the stronger disjointness follows because a nonzero relation a−b=2(c−d) would give a+2d=b+2c and contradict uniqueness of three-term multisets.

## The logarithmic floor

In a finite F-path of length j edges between sites ≤R, the terminal integer u(a_j) is a nonzero multiple of s^j, since r^j u(a_j)=s^j u(a_0). Hence j≤log_s((s−r)R+|t|). At all sufficiently large R every nonexempt site in the prefix has its predecessor in the same prefix. With E(R) the number of missing predecessors there, the path components therefore give

    P(R)−1 ≤ E(R) (1+log_s((s−r)R+|t|)).

If M=o(P²), then E=o(P) by the recovered template and the outsider inequality yields M(R)≥E(R)(P(R)−E(R)−2). Combining and taking liminf proves the logarithmic floor. If M/P² fails to tend to zero, multiplying by log R gives infinite limsup directly. A single complete geometric ray A={s^j:j≥0} attains the floor for integer s≥3. Indeed it is B₃: if two three-term sums differ, the first unmatched base-s digit must differ by a multiple of s; at s≥3 this exhausts one side at its smallest exponent, whereas every summand on the other side is larger.
