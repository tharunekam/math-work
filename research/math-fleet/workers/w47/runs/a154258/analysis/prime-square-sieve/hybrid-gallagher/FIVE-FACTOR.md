# A five-almost-prime alternative on a positive proportion of the original H2 domain

**Theorem (written analytic proof, not a Lean verdict).** There exist fixed constants epsilon,c1,c2>0 such that, for every sufficiently large X, at least c1 of the odd prime roots m in (X,2X] have at least c2 of their distinct original eligible offsets u=F_i+F_j^2 <= 2m with a genuine competing residual

    r=m^2+u-F_s-F_t^2,   m^2<r<(m+1)^2,

different from m^2, squarefree, and with Omega(r)<=5 and every prime factor > X^(1/20). The new indices are eligible. Each factor is private to this distinct displacement even in the full dyadic dictionary, outside the density-zero set of the earlier private-factor lemma. An alternative conclusion, on a possibly different positive fraction, gives Omega(r)<=6 and every factor > X^(1/12). Constants are not claimed explicit or large. Neither statement asserts primality, a density-one conclusion, or the unrestricted registered H1/H2 theorem.

The improvement over effa11cd7d82be2c8fdc9f821ea127c60737613f is to keep the uniform dimension-two lower and upper sifting functions but use an upper prime density arbitrarily close to ONE, not TWO, in the Richert subtraction. Restrict both index rectangles to offsets of a sufficiently small fixed power of X, and always use a strictly negative displacement d=F_s+F_t^2-u. The associated quadratic character is nonprincipal, including when -d is a square. A real exceptional zero can only HELP the needed upper estimate.

## 1. Uniform character-prime upper integral

Let 0<a<b<1/2 be fixed, and let G be a fixed nonnegative piecewise C^1 function with bounded derivative on [a,b]. Given any fixed eta>0, there is an epsilon>0 such that, for all sufficiently large X and every negative integer d with |d|<=X^epsilon,

    sum_(X^a<=p<X^b) [ (1+(d/p))/(p-1) ] G(log p/log X)
        <= integral_a^b G(s) ds/s + eta.

This also holds for endpoints and smooth weights converging to the stated ones on that compact interval. Here p is odd; choose epsilon<a. The conductor of the primitive real character inducing the Kronecker symbol (d/.) is <=4|d| and is >1. Every prime in the sum exceeds |d|, so no ramified or imprimitive correction occurs.

Use Gallagher's prime number theorem, e.g. O. Ramare, *Local models and pseudo-characters*, Chennai lectures 2010, Theorem 11.2, printed pages 59-60, https://ramare-olivier.github.io/Maths/ChennaiLectures2010.pdf . In its notation, take Q=X^(2 epsilon) and h=t, with t in [X^a,X^b]. For epsilon sufficiently small, Q^(a0+1)<=X^a and exp(sqrt(log t))<=Q eventually. The primitive character is included. Thus uniformly on this range, with the possible exceptional character and its zero beta fixed for this Q,

    theta(t,chi_d) = -1_(chi_d exceptional) t^beta/beta + E_d(t),
    |E_d(t)| <= (C exp(-c a/(2 epsilon))+o(1)) t.

The theorem's factor Delta is bounded by an absolute constant; the conversion from psi to theta costs O(sqrt(t) log^2 t). No assertion that the exceptional zero does not exist is made. The classical theorem, rather than a recent zero-free conjecture, suffices.

Integrate the weighted character-prime sum by parts using the nonnegative multiplier G(log t/log X)/(t log t); replacing p-1 by p costs o(1). The derivative of the exceptional main term is -t^(beta-1), so its Stieltjes contribution is nonpositive regardless of G's monotonicity. The endpoint and integral errors from E_d have absolute value bounded by C_G times (C exp(-c a/(2 epsilon))+o(1)): indeed |w'(t)| <= C_G/(t^2 log t) for w(t)=G(log t/log X)/(t log t), and the integral of 1/(t log t) over this fixed power interval is bounded. The unweighted prime contribution equals the displayed integral +o(1) by the PNT and partial summation. Choose epsilon sufficiently small. Strictly bounded endpoint perturbations by o(1) and uniformly converging weights have the same conclusion, either by partial summation or bounding their uniform difference by O(1) times the reciprocal-prime sum. This proves the lemma.

## 2. Richert weight, still using DHR dimension two

Write M=pi(2X)-pi(X), tau=1/2, mu=4001/1000. For fixed indices as below set A={m^2-d: X<m<=2X prime}. All elements are <=M^(tau*mu) eventually. Protect primes <= a fixed y0>=7 by requiring both competing indices congruent to their supplied counterparts modulo a common Fibonacci period P0. Thus d is divisible by every protected prime. For p>y0 the local density g_d(p)=nu_d(p)/(p-1)<=2/(p-1), where nu_d(p) counts reduced solutions to m^2=d mod p; put g_d=0 at the protected primes. For p not dividing d, nu_d(p)=1+(d/p). Remove root primes dividing d (none for the present small displacement). The uniform dimension-two product hypothesis and weighted Bombieri-Vinogradov remainders are exactly those in df38adaf53c0207a6368e543b71e67b1d8a77386; briefly, at squarefree l the local class error is bounded by 2^omega(l) E(l); Cauchy-Schwarz, interval Brun-Titchmarsh and BV absorb any fixed exponential divisor weight up to D=M^(1/2)/(log M)^B for B sufficiently large. This permits arbitrary logarithmic savings. The dimension constant is independent of d.

Use fixed U>1,V>U, put u=2U, v=2V, z=M^(1/v), y=M^(1/u), and V_d(z)=product_(p<z)(1-g_d(p)). DHR lower sieve gives S(A,z)>=M V_d(z)(f2(V)-o(1)). For z<=p<y, the upper sieve on A_p with level D/p gives

    S(A_p,z)<=M V_d(z) g_d(p)
       [ F2(V-log p/log z)+o(1) ] + R_p.

The DHR error in brackets is uniform: the arguments lie on a fixed compact subset of (0,infinity), since U>1, and replacing log D/log z by V introduces o(1). Summed remainders |R_p|, including the lower sieve remainder, are negligible compared with M V_d(z). Indeed p is outside the sieved set, and each squarefree product pl<=D appears at most omega(pl) times; increase the exponential divisor weight and the BV logarithmic saving. V_d(z)>>1/(log X)^2. These are the standard upper/lower sieve estimates used in the proof of the Richert threshold, cf. Kao, JNT 184 (2018), Section 5, upper bound on S(A_p,z), https://doi.org/10.1016/j.jnt.2017.08.011, and Johnston--Thomas, Forum Math. 2025, Lemma 2.5, https://doi.org/10.1515/forum-2025-0172 .

Define W=sum over a in A surviving p<z of

    r0+1-mu*U - sum_(z<=p<y,p|a)(1-log p/log y),

where r0 is the desired integer factor bound. With w(p)=(1-log p/log y)F2(V-log p/log z)>=0, the character-prime lemma of Section 1, applied to the corresponding fixed exponent interval (log M/log X tends to one), yields

    sum_(z<=p<y) g_d(p) w(p) <= I(U,V)+eta,

where

    I(U,V)=integral_(V*(1-1/U))^(V-1)
           F2(t)*(1-U+U*t/V)/(V-t) dt.

The substitution t=V-v*(log p/log M) verifies the limits and integrand. Since the small displacement is negative, the character never becomes principal; the exceptional term always has the favorable sign. No dimension-one lower sieve, dimension-one product hypothesis, GRH, or improved level of distribution is assumed.

Therefore

    W >= M V_d(z) [(r0+1-mu*U)f2(V) - I(U,V) - eta - o(1)].

The squarefree exceptional set on a fixed nonzero displacement is o(M V_d(z)) uniformly by 4e51ec193b4f074e44fffdafb2c8a8e3d7c869ab: its large-square estimate O(1/z+X^(-1/4+o(1))) in prime proportion, with z a fixed power, beats every logarithmic loss. Remove those entries at cost at most (r0+1-mu*U) times their count. For any squarefree surviving a,

    Omega(a) - log(a)/log(y)
       <= sum_(z<=p<y,p|a)(1-log p/log y).

Since log(a)/log(y)<=mu*U, positivity of the Richert weight implies Omega(a)<r0+1. Each positive weight is at most r0+1-mu*U. Thus if

    mu*U-1+(I(U,V)+eta)/f2(V) < r0,

there are at least c M V_d(z) distinct root primes supplying the desired squarefree residual, uniformly in d.

## 3. Rational certificate

The accompanying outward-rounded Fraction verifier uses the W47 DHR differential inequalities and published brackets alpha2 in (5.35,5.36), beta2 in (4.26,4.27). See 72fed24df886e46c67d1905d5157364e855a60ea for the original recurrence proof and source. The new grid is 1/4000; gamma is bounded by rational harmonic/log/exp series. Its final exact upper thresholds are:

    U=53/50, V=11,    eta=1/100:  4.9813400545378747 < 5
    U=107/100,V=39/4, eta=1/200:  4.9955046438376425 < 5
    U=121/100,V=59/10,eta=1/100:  5.9230168234210040 < 6

For the second row 1/v=2/39>1/20. For the third row 1/v=5/59>1/12. The second row proves the stated five-factor cutoff. The eta is a fixed additive allowance in the integral; it is obtained by shrinking epsilon in Section 1, not from an assumption about the distribution of a particular Fibonacci discriminant.

## 4. Positive fraction of the ORIGINAL inputs

Fix epsilon small enough for the selected parameters. Put K=log_phi X. Restrict supplied ordinary indices to [epsilon*K/5,epsilon*K/4], supplied squared indices to [3 epsilon*K/8,2 epsilon*K/5], and require i not divisible by 3. Restrict competing ordinary indices to [epsilon*K/20,epsilon*K/10], competing squared indices to [epsilon*K/5,epsilon*K/4], further restricting the competitors to the baseline congruence cylinder modulo P0. All indices are >=2 for large X. All competing offsets are strictly below all supplied offsets, and both are <=X^epsilon; distinct squared-coordinate values have gaps exceeding the full ordinary-coordinate range in each rectangle. Both rectangles consequently have order (log X)^2 distinct offsets, with constants depending on epsilon and P0. In particular d<0 and the residual lies strictly between m^2 and (m+1)^2. Parity and admissibility are preserved by the cylinder. Every supplied offset is in the original H2 shell; this is not a perturbed target. Constants in the positive fraction may be very small because epsilon is small.

Use the same normalized second moment as the eight/seven-factor proofs: for one fixed supplied pair, sum the indicators of qualifying competing residuals with weight 1/V_d(z), divide by the full competing rectangle size. The lower bound in Section 2 gives expectation bounded below by a fixed positive constant, since a fixed proportion of the candidates lie in the cylinder. The second moment is bounded uniformly in the supplied pair. For details, bound both qualifying indicators by survival at a much smaller fixed power z'=X^b' (e.g. b'=1/3000), compare normalizers at z and z' by the dimension-two product bound, and apply the dimension-four upper sieve as in 2c77d537fd39d6e08efc7c95f9374808e26a24ac and 4e51ec193b4f074e44fffdafb2c8a8e3d7c869ab. The independent-unit normalized pair product for unequal candidates is bounded on average by the collision estimate through (log X)^2 and the summable large-prime divisors of their nonzero differences thereafter. The diagonal is O((log z')^2/N)=O_epsilon(1), where N is the rectangle size. Those estimates apply unchanged to the new rectangles: each side has length a fixed positive multiple of log X, offsets are injective, and differences are <=X^epsilon. This is exactly the bounded-second-moment rather than vanishing-diagonal use of the earlier proof. The weighted BV error is negligible after normalization. Paley-Zygmund gives a positive probability of at least one such witness for each supplied pair.

Averaging over the supplied rectangle (whose cardinality is a positive constant times log^2 X, and whose offsets are distinct) proves the two positive-fraction quantifiers, since every shell has O(log^2 X) eligible offsets. Removing the density-zero set of roots in the previous full-dictionary squarefree/private-factor lemma preserves the bound. This concludes the proof.

## Scope and provenance

The work is independent of the live contiguous numerical blocks, fourth-shell ECPP and Fibonacci collision/triple-cross jobs. It improves the seven-factor bound on a possibly much smaller but still fixed positive fraction. It does not change the four-almost-prime result on fixed lines, does not assert an infinite set of true prime residuals at prime-root arguments, and does not solve H1, H2 or A154258. The classical Gallagher/DHR applications and the written deduction are not yet formalized in Lean. The numerical certificate proves the stated sifting-function inequalities only.
