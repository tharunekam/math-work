# Critical prime locations and concentration of the weighted successor sum

Let R be the ordinary Euler product with independent marks of means 1/p. Assume its distribution function has finite positive derivative d at a fixed real x in (0,1). Here all probabilities and sums include every parent, whether or not different parents produce nearby ratios.

## The location of the square-root-scale mark

Set H=Q² and let I be a bounded interval of length w>0. Let N_Q count the selected primes with locations v=p/Q. For a squarefree modulus M define C_M(s) as the maximum number of integers coprime to M in a closed real interval of length s. In particular C_M(s) is the largest number of reduced residues in floor(s)+1 consecutive integers, maximized over the initial residue modulo M. Put C(s)=inf_M C_M(s), taking M through the primorials (including 1). Then for every nonnegative continuous compactly supported f on (0,∞),

    limsup Q² E[1_{R∈x+I/Q²} ∫ f(v) dN_Q(v)]
        ≤ d x ∫ f(v) C(w v²/x) dv/v³.                              (1)

Consequently every vague subsequential conditional mark intensity, normalized by the actual fine-hit probability, is absolutely continuous on (0,∞). Its density there is at most x C(w v²/x)/(w v³). By the existing at-most-one mark theorem this bounds the distribution of the location of the single possible point, as a subprobability measure. In particular it has no finite positive atoms. If w b²/x<2 then C=1 throughout 0<v≤b, and on [a,b] the explicit conditional mass bound is min(1, x(a⁻²−b⁻²)/(2w)). The total conditional mass of the empty configuration remains unspecified.

To prove (1), delete the marked prime using its exact odds 1/(p−1), and then drop its required absence in the retained configuration. The retained product r now has the ordinary unconditioned law. Set t=Q(r−x)/x. For v in the compact support of f, a hit forces t=1/v+O(1/Q), uniformly with fixed I. If I has endpoints A,B, the possible p lie between r/(r−x−A/Q²) and r/(r−x−B/Q²). Their distance equals

    r w Q⁻² / [(r−x−A/Q²)(r−x−B/Q²)] = w/(x t²)+O(1/Q).

The denominators are positive on the retained gate. Each p is coprime to any fixed primorial M once Q is large. Each summand f(p/Q)/(p−1) is Q⁻¹[t f(1/t)+o(1)], uniformly on a fixed compact t-interval away from zero containing the gate. The measures Q·law(t) converge vaguely to d x dt, directly by the ordinary derivative. For fixed M, the jump discontinuities of C_M(w/(xt²)) on this compact interval form a finite set. Enlarging the interval length by epsilon, taking the limit, then decreasing epsilon to zero justifies integration, including exact integer endpoints. Changing variables v=1/t gives (1) with C_M. Nested primorials decrease C_M monotonically, and each is dominated by 1+floor(wv²/x). Passing to the limit proves the assertion. For the explicit bound, an interval of length less than two contains at most one odd integer and can contain one reduced residue.

There is a further restriction on the spatial tangent. For a fixed compact mark band [a,b] let ν be any vague subsequential limit of Q² P(Q²(R−x)∈·, at least one marked p/Q∈[a,b]). It is dominated by d times Lebesgue measure, by the full derivative. For every real T and L>0,

    ν([T,T+L]) ≤ d x ∫_a^b C(L v²/x) dv/v³.                        (2)

Apply (1) to a continuous upper cutoff of the mark band and to the spatial interval. The full marginal domination gives zero mass to both spatial endpoints. The right side is independent of T. Since C_M(s) ≤ (φ(M)/M)s+O(M), (2) gives

    lim_{L→∞} sup_T ν([T,T+L])/L = 0.

Indeed first fix M and divide by L, then let M grow and use the divergence of the sum of prime reciprocals. The complementary tangent therefore has mean density d uniformly over all long translated intervals. This conclusion does not require a convergence rate for the derivative and allows a nonzero critical component on bounded intervals.

## Which actual weighted successor families can carry logarithmic excess?

For squarefree parents A let R_A=φ(A)/A, T_A=1/(R_A−x)>0 and Q_A=1+xT_A. For prime p>P⁺(A) let n=Ap and δ=p−Q_A. On δ>0, T_n=pT_A/δ, e_n=n/T_n and U_n=(log n/log T_n+1/4)/(e_n log² T_n). Fix C₀>1 and require A≤P^C₀ where P≤p<2P is a dyadic scale. This includes all near-critical bounded log-height parents in that band.

Suppose the allowed p/P lie in a union E_P of at most K_P intervals inside [1,2], of total length λ_P. For 0<l≤1≤Y≤P/4,
   
    Σ_{p/P∈E_P, l≤δ≤Y, A≤P^C₀} U_Ap
      ≪_{x,C₀} [l⁻¹ + 1 + log log(3Y)] / log P
          · [λ_P + K_P (Y/P + P⁻¹ᐟ² + ω_x(P))].                   (3)

Here ω_x(P)→0 depends only on the derivative at x. For example use the supremum of |P(F(x+t/P)−F(x))−dt| over |t|≤10, increasing constants to handle bounded P (the scaled ratio offsets in the proof below are <10). Intervals need not have common centres at different P.

For every such parent R_A=x+x/(Q_A−1) with Q_A/P in the Y/P-enlargement of E_P. On [1/2,3], u↦Px/(Pu−1) is uniformly Lipschitz. Thus R_A lies in x+J/P, where J is a union of at most K_P intervals with total length O_x(λ_P+K_P Y/P). Use a common cutoff P² for all parent cylinders. These cylinders for distinct A are disjoint and have probability V(P²)/φ(A), with V(z)=∏_{p≤z}(1−1/p). Every parent has P⁺(A)<2P≤P². The omitted independent product loses at most the sum of B_q/q, q>P², of mean ≤1/(P²−1). Its loss is at most P⁻³ᐟ² with probability tending to one, uniformly in the parent. By the ordinary derivative, the full mass of the resulting enlargement of x+J/P is at most O_x([λ_P+K_P(Y/P+P⁻¹ᐟ²+ω_x(P))]/P). The union-CDF estimate can equally be made on open intervals enlarged once more by P⁻³ᐟ², so atoms at potential endpoints cause no problem. As V(P²) is comparable to 1/log P and 1/A≤1/φ(A), the sum of 1/A over all these parents is at most that bracket times O_x(log P/P).

On these edges T_A is comparable to P, T_n is at least a constant times P and log n≪_{C₀}log P. Therefore U_n≪_{x,C₀}P/(A δ log² P), including extremely small δ. For each parent there are at most two integers at distances l≤δ≤1, costing O(1/l); for δ in [2^j,2^{j+1}], j≥0, the elementary uniform upper sieve for primes bounds Σ1/δ by O(1/(j+1)). All the allowed lengths are less than P/2, with primes comparable to P. Sum to O(1+log log(3Y)). Multiplication by the preceding all-parent bound proves (3). The lower cutoff may vary by dyad. The elementary interval upper sieve used in this step is the same as in square-root-cutoff-tail-sieve.md. All inequalities sum actual positive U_n, so also bound the part of a positive discrete-minus-nonnegative-model excess attributed to these edges.

In particular, fix K and allow the centres of at most K intervals to move arbitrarily from one dyad to the next, with λ_P→0. For any fixed 0<l<Y<∞ their entire bounded-offset contribution through P≤X is o(log log X). More strongly, there exist l_P↓0 and Y_P↑∞, depending only on x, K and the widths, for which this remains true. Indeed the bracket in (3) without the Y/P term tends to zero, so choose a common W_P→∞ sufficiently slowly that l_P=1/W_P and Y_P=W_P make the numerator in (3) tend to zero. A monotone choice follows by using a tail supremum of the errors. The stated sum now follows from Σ_{j≤log₂ X}o(1/j)=o(log log X). The same holds for bounded offsets when the number of intervals grows with K_P(ω_x(P)+P⁻¹ᐟ²)→0, λ_P→0 and K_P Y/P→0. This rules out concentration of the corresponding real-centre successor excess on a bounded number of shrinking prime-location bands, even if each band has arbitrarily many parents and primes. It leaves dispersed families and larger or smaller offsets open.

For fixed offsets [l,Y], (3) also bounds the full contribution on any collection of dyads P=2^j with Σ_j 1/j finite. This is an absolute convergence statement and allows every parent on those dyads. Conversely, if the bounded-offset positive mass up to dyad J is at least c log J along a sequence J→∞, there is τ>0 such that the dyads with mass at least τ/j have positive upper logarithmic density. Indeed the mass on the other dyads is at most τ Σ_{j≤J}1/j, and (3) for E_P=[1,2] bounds the rest by O(Σ_active 1/j). On any sequence of such active dyads, normalize the weights U_Ap by their actual total. Every subsequential weak limit of the resulting prime-location measures on p/P∈[1,2] has a bounded density. To see this, apply (3) to any interval, divide by τ/j and enlarge the interval slightly before passing to a weak limit. The bound is O_{x,C₀,l,Y}(length/τ). Thus if this specific sector explains a positive logarithmic share of the required signed excess, the contributing prime locations must spread across positive relative length at a positive logarithmic density of scales. This is stronger than requiring an unbounded raw number of parents or primes.
