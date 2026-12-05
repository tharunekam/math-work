# Exponential bounds for digital bias in finite integer B₃ sets

The base unweighted dissociated bound and base-b word-frequency corollary were already proved in DissociatedSpectrum.md and DigitFrequencyCorollary.md. This note records their entropy formulation with weights, prescribed position phases, and counting on arbitrary position subsets. B3TangentFourierRestriction.md treats the different case of arbitrary separated real frequencies.

Fix an integer M≥2 and a finite integer B₃ set A contained in [0,M). For every integer m≥2, write e_m(t)=exp(2πit/m). A frequency family Λ⊂ℤ/m is dissociated if the only relation ∑_{j∈Λ} ε_j j=0 modulo m with all ε_j∈{−1,0,1} is the identically zero relation. Frequencies and phases in the following bounds may depend on A, m, and M.

## Weighted entropy and the large spectrum

Let w be a probability mass on a nonempty subset of A, let μ be the pushforward of w modulo m, and let ν=μ*μ*μ. Set

    C=6 ceil((3M−2)/m),     D_m(ν)=∑_x ν(x) log(mν(x)).

There are at most ceil((3M−2)/m) admissible integer triple sums in a residue class: the whole range 0,…,3M−3 contains 3M−2 integers. Each integer sum has at most six ordered representations in A, by B₃, including the cases of repeated entries. Thus

    ||ν||∞ ≤ C ||w||∞³,     D_m(ν) ≤ log(m C ||w||∞³).                 (1)

For every dissociated Λ one has the entropy inequality

    ∑_{j∈Λ} |μ̂(j)|⁶ ≤ 4 D_m(ν).                                      (2)

Here Fourier coefficients are expectations of the characters, with either fixed sign convention. To prove (2), put U for the uniform law on ℤ/m and choose phases c_j of modulus one such that E_ν Re(c_j e_m(jx))=|ν̂(j)|. For |t|≤1/2 and |y|≤1, log(1+ty)≥ty−t². For nonnegative t_j≤1/2 this implies

    E_U exp(∑_j t_j Re(c_j e_m(jx))) ≤ exp(∑_j t_j²).

Indeed the expansion of the product ∏_j(1+t_j Re(c_j e_m(jx))) has constant coefficient one by dissociation; all other character terms average to zero. The finite entropy inequality E_ν F−log E_U exp(F)≤D_m(ν) follows by Jensen on the ν-positive support, or from relative entropy against the tilted uniform law. Take t_j=|ν̂(j)|/2. This gives (2), since ν̂(j)=μ̂(j)³.

In particular, for uniform w on a B₃ subset B⊂[0,M) at modulus M, every dissociated subset of its δ-large spectrum {|μ̂|≥δ} has cardinality at most 4δ⁻⁶ log(18M/|B|³). Every frequency in the δ-large spectrum lies in the signed span of any maximal such dissociated subfamily: a frequency outside that span could be added while preserving dissociation. This remains valid for subrows as small as a specified fixed proportion of any given row.

## Counting exceptions with prescribed phases

For K=|Λ|≥1, any phases c_j and 0<δ≤1, let B consist of the points of A such that

    (1/K)∑_{j∈Λ} Re(c_j e_m(ja)) ≥ δ.

If B is nonempty, take w uniform on B. Then Kδ⁶≤∑|μ̂(j)|⁶ by the triangle inequality and Jensen. Applying (1) and (2) gives the explicit bound

    |B| ≤ (m C)^(1/3) exp(−Kδ⁶/12).                                   (3)

At m=M the leading constant is at most (18M)^(1/3). If the condition uses absolute value of the complex average, divide into four sectors and choose the corresponding constant phase rotation. A threshold δ in modulus yields a real threshold δ/√2 for at least one of those four rotations. The corresponding bound is 4(m C)^(1/3) exp(−Kδ⁶/96). Conjugate phases, including phases varying across digit positions, are allowed.

## Prescribed digits, sparse observations, and uniform counting

Take M=b^L for an arbitrary fixed integer b≥2. Every subfamily of the characters with frequencies b⁰,…,b^(L−1) modulo M is dissociated: the absolute value of a nontrivial signed sum is at least one by the largest differing power and is at most (b^L−1)/(b−1)<M. For fixed h≥1 the dilated frequencies h b^j are likewise dissociated after discarding at most c_h=ceil(log_b(2h))+1 of the last positions; every possible nonzero signed sum then has absolute value strictly below M. Let J⊂{0,…,L−1} contain K indices. For every fixed threshold δ>0, deleting c_h indices reduces any modulus-δ exceptional average to a modulus-δ/2 exceptional average on the retained indices once K≥2c_h/δ.

Consequently, for every fixed δ>0 there are constants C_(b,δ),c_(b,δ)>0 such that, simultaneously for all lengths L, subsets J with |J|=K≥1, and B₃ sets A⊂[0,b^L), the number of a for which the observations

    {b^j a / b^L},    j∈J

have interval discrepancy greater than δ is at most C_(b,δ) b^(L/3) exp(−c_(b,δ) K). To see this, the Erdős–Turán inequality gives some 1≤h≤H(δ) for which the corresponding normalized exponential sum exceeds a positive η(δ), uniformly in the interval and sample size. One can instead use trigonometric majorants and minorants of finitely many grid intervals: a grid of mesh <δ/10 detects every discrepant interval with discrepancy >δ/2 on the grid; approximate each fixed interval from above and below by trigonometric polynomials whose integrals differ from its length by <δ/8. This produces the same finite alternatives by bounding their nonconstant Fourier coefficients. Discard the uniformly bounded final positions as above and sum the modulus estimates over h≤H. The finitely many smaller K are absorbed by the leading constant using |A|³≤18 b^L.

An interval [r/b^s,(r+1)/b^s) checks a specific s-digit word in the terminating expansion, with leading zeroes allowed. Hence the same uniform bound applies to biased word frequencies on any chosen set of K positions, even though different observations may share digits. For K≥θL this yields an exponential saving in L and a power saving compared with b^(L/3). In particular an integer set constrained entirely to a fixed digital bias on a positive fraction of digit positions has o(M^(1/3)) B₃ capacity along the corresponding sequence of cutoffs. The same proof permits changing which positions are tested at every cutoff. It also allows changing the tested interval at each position with a fixed common target word shifted on the circle: in the finite Fourier expansion the shifts are simply individual phases. For wholly unrelated intervals a factor from the fixed grid suffices by grouping positions into the finitely many possible intervals.

These are finite integer consequences of triple uniqueness. A typical base-b normal sequence can still have a singular tangent distribution, so these restrictions alone leave the unrestricted cubic growth problem open.
