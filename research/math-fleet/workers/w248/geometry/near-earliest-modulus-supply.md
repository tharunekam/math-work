# An essentially sharp count of moduli with nearly earliest nonpure translations

Let α=((3+√13)/2)^(1/4), let λ=α⁸, and use the original signed markings of SL₂(ℤ/n). Suppose h=h(N)→∞ and h=o(log N). The number of n∈[N,2N] for which a genuinely nonintegral translation lift exists by radius 2 log_α n+h is

    exp(Θ(h log((log N)/h))).

Here a genuinely nonintegral translation lift is an integral determinant-one product reducing to ±Tᵏ whose lower-left entry is nonzero. The lower bound already holds with the true shortest signed translations satisfying n exp(−O(h))≤|k|ₙ<n/2. Thus the exponents are n^(1−o(1)), and both signed lifts are reached. Each nonpure word has length ≥2 log_α n−O(1), by uniform-translation-circle-injectivity.md. The upper bound even counts moduli supporting an alternative nonpure spelling of a small exponent. The constants are absolute. In particular every sufficiently large dyadic interval has polynomially many such levels when any sufficiently small fixed positive multiple of log n is allowed as excess (with the exponent and the lower bound on |k| depending on that multiple).

## All possible witnesses in a dyadic interval

Write L=floor(2 log_α(2N)+h). A nonpure integral W with marked length ≤L reducing to ±Tᵏ at some n∈[N,2N] has (2K+8)||W||+2≥N², where K is its largest positive normal-form run. The sparse-word argument of marked-cusp-sparse-window.md gives a *single* basket of at most exp(O((h+1)log(2+L/(h+1)))) integral matrices covering all of these W. Indeed its proof uses only the numerical lower bound N² on (2K+8)||W||+2 and the common upper length L. Equivalently the maximum-run cost loss absorbs log(K+3), then the deviation from maximising runs is O(h+1); the remaining marked choices and their positions give this binomial bound. Both signs add just a constant factor.

For each W choose a fixed shortest integral spelling and split W=P Q⁻¹ with both pieces of marked length ≤L/2+O(1). At a level where W≡±Tᵏ, the integer vector e₂ᵀP∓e₂ᵀQ is zero modulo n. It is not zero integrally, since that would make W itself triangular. A fixed nonzero entry has absolute value O(α^(L/2))=O(N exp(O(h))). Each admissible n≥N therefore has the form a/j, with 1≤|j|≤exp(O(h+1)); this pays for the modulus without a subpower divisor-function loss. The claimed upper follows.

## A binomial family in every dyadic interval

Set B=T³ S T⁻³ S⁻¹=[[10,3],[3,1]]. Its positive expansion is R³L³, where R=T and L=[[1,0],[1,1]]. Its expanding eigenvalue is λ, with every entry of Bʲ comparable to λʲ for j≥1. For an integer h₀ between 1 and c log N, with c a sufficiently small absolute constant, take

    J = floor(log_λ(N)/2) − 5(h₀+1).

Form W=W₁⋯Wⱼ from B or TB at each position, using exactly h₀ of the latter. Write W e₁=(x,y)ᵀ. Entrywise B≤TB≤(4/3)B gives c₀λᴶ≤y≤C₀(4/3)^h₀ λᴶ; also 3≤x/y≤13/3. In particular y<√N/C₁ for any specified fixed C₁ once the harmless additive shift in J is enlarged if necessary. Distinct choices yield distinct first columns. The words have successive runs R³ or R⁴, separated and terminated by L³, and the positive monoid is free. If two matrices had the same column they would differ on the right by Rᵏ. For positive k this contradicts their common final L, and for negative k interchange the two words.

Choose t largest with cₜ y≤N/16, cₜ=(Bᵗ)₂₁, and put dₜ=(Bᵗ)₂₂. The recurrence cₜ₊₁=11cₜ−cₜ₋₁ shows N/176<cₜ y≤N/16. There is a bounded integer 9≤a≤176 such that

    A=Bᵗ TᵃW,     n=A₂₁=cₜ(x+a y)+dₜ y,     N≤n<17N/16.

Explicitly take the ceiling of N/(cₜy)−x/y−dₜ/cₜ. This bounded adjustment avoids any restriction of the lower bound to a lacunary sequence of intervals.

The form Q(x,y)=x²−3xy−y² is invariant under B. The conjugate A T A⁻¹ reduces modulo n to Tᵏ for k=Q(x+a y,y), since the upper coordinate of A e₁ squares to this value modulo n. The adjusted slope a+x/y gives 50 y²<k<40000 y². By the bounds on y this is between n exp(−O(h₀+1)) and n/2; if needed a fixed further additive shift in J handles the finitely bounded constants simultaneously. The word for the conjugate has signed length ≤16(t+J)+2h₀+2a+1. Since cₜ y≤N/16 and y≫λᴶ, one has t+J≤log_λ N+O(1), giving the radius

    2 log_α n + 2h₀ + O(1).

Its other signed lift costs at most two more (or flip a rotation mark).

There are at most O(h₀+1) possible t and boundedly many a. Within one common (t,a), distinct first columns give distinct n: equality implies cₜ divides y−y′ since gcd(cₜ,dₜ)=1, whereas both y,y′<cₜ. With y=y′ also x=x′. Consequently there are at least binom(J,h₀)/O(h₀+1) actual levels in [N,17N/16]. For h→∞ choose h₀=floor(h/4), absorbing the fixed additive length constant. The binomial estimate completes the lower bound with the matching entropy order. At fixed small h₀ the same construction already gives a power of log N at a fixed additive cutoff.

The exact integer replay in verify-near-earliest-modulus-supply.mjs tests 6,457 input matrices in four genuinely large intervals, verifies the determinant and conjugated signed matrix congruence, and checks the prefix-fibre injections. Its largest case J=32,h₀=3 gives 4,960 distinct physical levels; 4,495 already share one and the same (t,a). The near-optimality estimate uses the preceding general integral norm bound; this finite replay does not compute the full sphere spectra of its enormous moduli.
