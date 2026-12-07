# Cubic localization of local two-variable labels and reduction to three residual planes

This gives the higher-dimensional analogue of df2436da without asking for globally bilinear labels on F_p². Let F be the actual separately Freiman-six scalar or finite-vector output on E⊂F_p³. Suppose there is already a transverse square Q² of side N and step q≠0 on which a set of direction pairs h=(h₁,h₂) of relative density β has actual rectangle certificates. The m≤J generating frequencies agree there with single biaffine polynomials P_i(I,J)=c_i+u_i I+v_i J+w_i I J in the two **local indices** of Q². Only relative density β is required; the agreement set can be arbitrary. For each of those h, genuine marked original rectangles have joint density at least b in the three physical variables (two origins and height). Their marked mixed output differences are compared by a local homomorphism on the chord Bohr set of these generators with radius ρ≤1. The conditional two-dimensional theorem at df2436da can produce such a transverse model when applied to the joint raw generators after a separately Freiman restriction and when its lower edge conditions hold.

Fix the required preliminary fully marked leaf side L. A hierarchy of *short* cubic, square and linear recurrences works on Q² with constants independent of the ratio p/N. Define
    T=ceil(128L/ρ), U=T^J, W₁=4UL,
    Q₂=ceil(2048 L W₁ U/ρ),
    S=[2²⁰(2J+1)(Q₂+1)]^(128(2J)(2J+1)), W₂=4SW₁,
    Q₃=ceil(2¹⁶ L U S³ W₁²/ρ),
    R=[2²⁰(J+1)(Q₃+1)]^(4096J(J+1)), W₃=4RW₂.
Zero labels may be padded, and J≥1. Require N,p≥W₃. The logarithms of W₃ and R are bounded by log(2L/ρ) times a fixed polynomial in J+1. Thus this use of *local* bilinear polynomials preserves power-length boxes when rank and losses are quasi-polynomial in the original density.

Average the two physical base coordinates of the true rectangles against the directions in Q² and all heights. Choose a single pair (a,b₀) so that the selected genuine rectangles yield a set D in the corresponding translated transverse square times the full vertical field of relative density γ≥bβ. Write x=a+h₁, y=b₀+h₂. At each (x,y) in the projection, the actual residual is
    M(x,y,z)=F(x,y,z)−F(x,b₀,z)−F(a,y,z)+F(a,b₀,z).
Its pair differences in z obey the original, direction-specific local chart on the genuinely marked points. All four terms above are defined there.

Order z along the q orbit and partition all three index axes into blocks of [W₃,2W₃]. On each block pair for the horizontal indices the biaffine polynomial can be rebased at its starting corner without changing w_i. By the cubic recurrence at b8f0c9ee, choose 1≤r≤R so ||q r³w_i/p||≤1/Q₃ for all i. Split the three blocks by residues modulo r, then each chain into lengths [W₂,2W₂]. Write a′,b′ for the horizontal integer index origins of one resulting paired chain; these include their ordinary offsets in the original Q. By the square recurrence on the 2J phases q r²(u_i+w_i b′)/p and q r²(v_i+w_i a′)/p choose one s≤S bringing their s² multiples within 1/Q₂. Split all three chains by s and into lengths [W₁,2W₁]. Let e,f, with 0≤e,f<2W₂, be the two offsets in the prior chains. At local indices i,j on the new chains the transverse coordinates are a′+r(e+si), b′+r(f+sj). Write C_i=P_i(a′+re,b′+rf); ordinary Dirichlet selects 1≤t≤U satisfying ||qrs t C_i/p||≤1/T for all labels. Use that t on all three coordinates to split into final leaves of [L,2L]. All interval splitting is possible by construction. The choices of s,t may depend on the horizontal pair of blocks, and all resulting ordered boxes still partition the full starting region with a common physical step qrst per leaf.

The precise expansion of qrst·P at the last two chain coordinates has constant qrst C and remaining terms
    t i [q r²s²(u+w b′) + q r³s²w f],
    t j [q r²s²(v+w a′) + q r³s²w e],
    t i j q r³s³w.
The ordinary chain bounds i,j<2W₁, e,f<2W₂ imply the circle distance of the full phase from zero, at every valid pair before the t split, is at most
    1/T + 4W₁U/Q₂ + (8W₁ U S²W₂+4W₁² U S³)/Q₃
    ≤ ρ/(64L).
In particular every |n|≤2L multiple of the physical step qrst belongs to that pair's original chord Bohr set; 2π·2L·ρ/(64L)<ρ. One leaf has genuine density ≥γ. Its residual M is affine in the z index on the true retained sites of each individual vertical row; no regularity of that affine formula in x or y is assumed.

If L≥2γ⁻³, as in df2436da two distinct heights z₁,z₂ can be fixed so that D′={(x,y,z)∈D:(x,y,z₁),(x,y,z₂)∈D} has relative density ≥γ³/2. These are height indices on the leaf. Define exactly three residual-plane maps on their **respective genuine projections**:
* A(x,z)=F(x,b₀,z)−F(a,b₀,z).
* B(y,z)=F(a,y,z).
* C(x,y)=(M(x,y,z₁),M(x,y,z₂)).
Each is separately Freiman-six there, with C vector-valued even for scalar F. This follows by adding or subtracting the appropriate genuine coordinate restrictions; each variable occurring only as a constant also preserves all equal-length sums. For every (x,y,z)∈D′ the identity is
    F(x,y,z)=A(x,z)+B(y,z)+[(z₂−z)C₁(x,y)+(z−z₁)C₂(x,y)]/(z₂−z₁).
Therefore simultaneous biaffine models of these **three** maps on any further common-step box and positive-density subset give one trilinear polynomial there. The multipliers use the original height index, an affine function of every further positive-step height index. The placement of C on (x,y) ensures the interpolation cannot create a z² term. Previously a collection of unorganized slice terms remained in the model; grouping the fixed-height differences is necessary.

**Quantified example.** In F₆₅₅₃₇ take the genuine digit set E=A³ with A={i+211j:0≤i,j<22}; the explicit source defines F by a trilinear polynomial in the two digits of each axis and additional mixed face terms. These sets have true separate Freiman-six and eight laws by no carry, and all unrestricted rectangle origin marginals are physical constants times 1_A at each supported direction. The varying extra label is a product of two digit-affine transverse maps plus a constant; it is genuinely locally biaffine and need not be globally biaffine in the physical coordinates. The finite test retains a non-product subset of original sites and checks the true height anchors and a single polynomial on each of 1,200 boxes with physical steps 2,4,8. It verifies 17,763 original agreements, 226,800 local short-step conditions and 3,840 exact nested expansions. These small-field checks exercise the formulas, not the asymptotic scale hypotheses.

This milestone reduces the three-dimensional reconstruction with local polynomial generator charts to three genuine residual-plane agreement problems. A separate hereditary pair extraction on restricted projections is needed to solve those simultaneously in general, and the input frequency charts are not unconditional. The Lean components give the Taylor expansion and true residual interpolation; their exact native pass is pending.