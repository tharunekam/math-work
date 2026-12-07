# Actual real centres with divergent potential in the near-critical short-successor layer

Let R_m=φ(m)/m and T_m=(R_m−x)⁻¹ when R_m>x. Put e_m=m/T_m and U_m=(log m/log T_m+1/4)/(e_m(log T_m)²). For continuum many irrational x in (0,1) there are positive squarefree successors m=Aq, q their largest prime, with divergent total U_m, satisfying, on the dyad H<T_m≤2H,

    H≤m≤H exp(O(log H/log log H)),       q=H^(1/2+o(1)).

All offsets q−Q_A, Q_A=1+xT_A, are positive and less than T_A^(4/7). They exceed a/[e_A log(4AT_A)] eventually for each fixed a>0. Every one of these labels misses the adaptive capped-prime score, even with a freely chosen cap, by w28-capped-score-critical-gap.md.

Along the selected ancestry, T_A is comparable to A(log A)². Thus these centres obey the power estimate T_A=A^(1+o(1)) along the constructed chain. They violate the sharper necessary cylinder estimate T_A=o(A log A) for a finite ordinary derivative. Divergent actual child potential is the conclusion here; the signed difference between the discrete short-prime kernel and 2.1 times its integral is a separate condition.

## A local harmonic prime-pair lower bound from the ordinary PNT

Take X large, B comparable to (log X)² and Y=exp(log X/log log X). In either J=[X,5X/4] or J=[7X/4,2X] there is a prime P for which

    Σ_{q prime in J, 10B<q−P≤Y} 1/(q−P) ≥ c / log log X.

For t between C B log X and Y, partition J into at most O(X/t) intervals of length at most t. The prime number theorem gives N comparable to X/log X primes in J. Cauchy's inequality applied to the cell counts gives at least cXt/(log X)²−N/2 unordered pairs of distinct primes in common cells. At most (10B+1)N pairs have separation at most 10B. Choosing the absolute C large leaves at least c'Xt/(log X)² pairs with separation in (10B,t]. Integrate this bound against dt/t². Each pair with gap d>10B contributes at most 1/d to the integral. Dividing by N yields some left endpoint P with reciprocal sum at least c log(Y/(C B log X))/log X, as asserted.

## Nested Euler ratios

Start from a sufficiently large prime A₁. At each step put A=Aⱼ, L=log A, B=L² and X=AB. Choose one of the two intervals J and the prime P furnished above, and set Aⱼ₊₁=AP. Let x=lim R_{Aⱼ}. All selected primes increase. The sum of their reciprocals is small, so x≥1/2 if A₁ was sufficiently large.

The next selected prime P' after P is at least AP(log(AP))². The total reciprocal tail starting at P' is O(1/P') by geometric growth. Writing τ for the loss of the product from this remaining tail gives

    Q_A=R_A/(R_A−x)=P/[1+(P−1)τ],     0≤P−Q_A≪P²/P'≪1.

It follows that T_A is comparable to P, e_A comparable to 1/B, and e_A tends to zero. The strict inequalities R_A>x therefore force x irrational, since a positive defect φ(A)−xA at a fixed rational x is bounded below by the reciprocal of its denominator.

Take all the q in the prime-pair bound and write d=q−P. The exact identities

    e_{Aq}=e_A(q−Q_A),       T_{Aq}=Aq/e_{Aq}

give e_{Aq} comparable to d/B. In fact e_{Aq}≥(A R_A/P)d>2, since P≤2AB and R_A≥1/2. Also e_{Aq}≪Y/B. Thus m≥H, log(m/H)≤log Y+O(1) and log H=(2+o(1))L. Since q is comparable to A L² this yields the claimed square-root exponent. The short offset is comparable to d, with an upper bound Y+O(1)=T_A^o(1) and a lower bound 10B. The possible arithmetic cutoff is O_a(B/L).

For each such q we have U_{Aq}≥c B/(L²d). The harmonic prime-pair lemma gives a total ≥c/log L per generation. Since L_{j+1}=2L_j+2log L_j+O(1), log L_j=j log 2+O(1). Hence the total diverges. Distinct generations give different integer labels. Choosing different J at the first differing generation changes 1/P by a fixed multiple of 1/X, while both subsequent reciprocal tails are O(1/X²); this separates the limiting centres and proves the continuum assertion.

## Single-chain upper bound and the exponent two

For a centre x in (0,1) take a positive parent n, T=T_n, L=log n, B=T/n. Consider all its positive short successors p>Q_n with p−Q_n<T^(4/7), e_{np}≥c₀ and log(np)/log T_{np}≤C₀. If T≤n^C for fixed C, then their combined potential is at most

    C'_{x,c₀,C,C₀} (1+B log log(3n))/L².

Indeed log T_{np}≥L/C₀. With δ=p−Q_n one has e_{np}=δ/B, so each summand is O(B/(δ L²)). The part 0<δ≤2 contributes O(1/L²), using e_{np}≥c₀ and the bounded number of available integers. In 2ⁱ<δ≤2ⁱ⁺¹, i≥1, the short-interval Brun–Titchmarsh inequality gives O(2ⁱ/i) primes, hence O(1/i) for the sum of reciprocals of the offsets. Summing i≪log T≪log n proves the estimate. The short-interval upper bound is the interval case of Montgomery and Vaughan; one statement is in https://math.mit.edu/~drew/PrimeGapsOberwolfach3.pdf.

Along any single chain with log nⱼ₊₁≥(1+η)log nⱼ, if Bⱼ≤(log nⱼ)^(2−δ) for fixed δ>0, the displayed upper estimates are summable. The same holds for a bounded union of such chains. In particular it holds along every such chain at a finite-derivative candidate, where the cylinder separation gives Bⱼ=o(log nⱼ). The exponent 2 is attained by the constructed divergent chain. This establishes the sharp power of log n in the single-chain comparison, up to factors of log log n.

More generally, at a finite-derivative candidate form logarithmic blocks 2ʲ≤log n<2ʲ⁺¹. The per-parent bound is uniformly o(j/2ʲ). If near-critical children contribute at least cJ up to blocks j≤J along an unbounded sequence, the numbers Mⱼ of distinct contributing parents cannot be O(2ʲ/j) uniformly in j: under that bound each block contributes o(1), so the cumulative sum is o(J). Thus such critical mass would require limsup Mⱼj/2ʲ=∞.
