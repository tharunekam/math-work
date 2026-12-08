# A short-interval amplification for a large quadratic Weyl sum

Let (0<δ≤1), (δ^6N≥2^{19}), and let (lvertsum_{j=0}^{N-1}e(θj²+bj+c)vert≥δN), where (e(t)=exp(2πit)). Then there are integers (1≤q≤80δ^{-2}) and (z) for which

[
  δ^8N²,|qθ-z|≤2^{23}.
]

No logarithmic factor or rational-approximation alternative is needed in this base case.

1. Expand the squared sum into its diagonal and the real parts of the original positive-shift overlaps. Each overlap at (h) has norm at most (N-h). The shifts with norm at least (δ²N/8) therefore form a set (S) of at least (δ²N/4) distinct integers in ([1,N)). For such an (h) the complex overlap is a unit scalar times a linear geometric sum at frequency (2hθ). The elementary geometric-sum bound (1/(2|2hθ|)) gives (|2hθ|≤4/(δ²N)), including exact integral frequencies by direct inspection.
2. Set (L=lfloor δ²N/128floor). The assumption implies (δ²N/256≤L≤δ²N/128), (1≤L≤N). Partition ([0,N)) into at most (2N/L) consecutive intervals of length at most (L). One contains at least (δ²L/8) actual elements of (S). Subtract its smallest hit (h₀) from all its hits. The resulting set (Rsubset[0,L)) has density at least (σ=δ²/8), and every (rin R) satisfies (|r(2θ)|≤ε=8/(δ²N)).
3. Use the original pair amplification of worker 89d0cbc0. Here (σ²L≥δ^6N/16384≥20) and (2Lε≤1/8<1/2). It supplies (1≤t≤5/σ) with (σ²L|t(2θ)|≤40ε). Take (q=2t). Then (qδ²≤80) and (δ^8N²|qθ|≤40·8·16384=5242880<2^{23}).

For the pair amplification itself, collision in ordinary blocks gives a short separation (t). Collision modulo (tK) yields a second pair of genuine hits whose separation is (kt), (k≥K). The short residual multiplied by (k) cannot cross a half-integer. Hence its error is at most (2ε/k). This uses the same two-pair argument in every translated interval, independent of the original linear and constant coefficients.

The actual original overlap identity and dense proper-shift extraction have Lean source at e40e50be. The finite pair and varying-denominator arguments have source at 89d0cbc0 and their separate exact-source checker is run 48036018435. The full statement above still requires native verification of all connected source.
