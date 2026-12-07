# Full-window denominator moments at a nonattained rational centre

Let x=a/b∈(0,1) be rational in lowest terms and not equal to any squarefree Euler ratio. Fix C>0 and H→∞. The full product prefix through H has discrete weights V(H)/φ(m) on R_m=φ(m)/m, for squarefree m with P⁺(m)≤H. Here V(H)=∏_{p≤H}(1−1/p). Select *every* such label satisfying |R_m−x|≤C/H and set w_m=H V(H)/φ(m). In particular no mark in a square-root-size prime range is required.

Write c₀/d₀=φ(m)/m in lowest terms, g=m/d₀. Use the layer variables J_i=gcd(c_i,φ(d_i)), c_{i+1}=c_i/J_i, d_{i+1}=φ(d_i)/J_i and W_s=∏_{0≤i<s} J_i^(s−i) from critical-denominator-layers.md (968a5069a7f06a04014499e8964b90c6890946df). For every fixed integer s≥2,

    Σ w_m / W_s = o_{x,C,s}(H^(1−s)/(log H)²).                     (1)

For one layer,

    Σ w_m / J₀ = o_{x,C}(1/log log H).                              (2)

If the full Euler CDF has finite positive derivative at x, consider a fixed nondegenerate bounded interval I and draw the bits conditional on R∈x+I/H, with R the infinite product. Define the layers using its *prefix* through H. Then

    W_s / [H^(s−1)(log H)²] → ∞     (s≥2),      J₀/log log H → ∞

in conditional probability. In particular J₀²J₁ must exceed every fixed multiple of H(log H)² with conditional probability tending to one. These implications cover the complementary contribution with no critical prime mark. They constrain an ordinary tangent, without establishing that a tangent exists or is impossible.

## Counting the entire prefix

Every possible parent, on either side of x, satisfies the sharp rational rank bound since no sorted prefix can attain x. If r=ω(m), it gives 2^r≫_x log H. All but at most one support prime is odd, while g is squarefree; hence v₂(c₀)≥r−2. There is a fixed power-of-two modulus M=M(H) comparable to log H and dividing b c₀ for every parent at this H: take the largest power of two below a sufficiently small fixed multiple of log H.

The nonzero signed integer k=b c₀−a d₀ satisfies |k|≤bC d₀/H. Fix k. The denominator d₀ then lies in d₀≥H|k|/(bC) and in the congruence a d₀≡−k modulo M. If soluble, this prescribes a single class modulo M'=M/gcd(M,a) comparable to log H. Also gcd(d₀,φ(d₀))=1. Indeed a prime surviving in the denominator of a squarefree Euler ratio does not divide φ(m), whereas φ(d₀) divides φ(m). Given k and d₀, c₀ is forced; the reduced Euler ratio admits at most one squarefree label by largest-prime cancellation.

We need the following elementary uniform bound. For X≥cH and any class modulo a power M' comparable to log H, the count of integers d in [X,2X] in that class with gcd(d,φ(d))=1 is o(X/M'), uniformly in X and the class, for any fixed c>0. To prove this, first choose a finite set L of small odd primes with ∏_{ℓ∈L}(1−1/ℓ)<ε. For each ℓ∈L choose finitely many odd primes q≡1 modulo ℓ whose product of factors (1−1/q) is at most ε/|L|. This is possible by the divergent prime harmonic sum in that fixed reduced arithmetic progression. A cyclic integer d is either coprime to all ℓ or is divisible by a particular ℓ and by none of its selected q's, since ℓ|q−1|φ(d) would contradict cyclicity. The allowed union of residues therefore occupies at most 2ε of the classes of an odd, fixed modulus P, consisting of all these test primes. Overlap among tests causes no problem for the union bound. The CRT gives at most 2ε X/M'+O(P) integers in [X,2X] in a chosen class modulo M'. As H increases the error becomes negligible absolutely relative to X/M'. Finally let ε→0. This argument requires no uniform prime-number theorem in varying progressions. For background, the classical global density of cyclic integers is asymptotic to e^(−γ)/log log log X; see P. Pollack, “Numbers which are orders only of cyclic groups,” Proc. Amer. Math. Soc. 150 (2022), DOI 10.1090/proc/15658.

Now φ(m)=gc₀ with c₀ comparable to d₀. The exact layer inequality gW_s≥c₀^s gives

    w_m/W_s ≪ H/[d₀^(s+1) log H].

For a fixed k, sum this bound over successive dyads beginning at H|k|/(bC). The uniform cyclic-number count gives o(H^(1−s)/[(log H)² |k|^s]), with a little-o multiplier independent of k. Summing over signed nonzero k proves (1).

For s=1 truncate labels at N=exp(4(log H)²/log log H). The Rankin estimate from the critical-layer paper with Y=H gives Σ_{m>N,P⁺(m)≤H}1/φ(m)≤H^(−3+o(1)). After normalization its contribution to (2) is negligible. The remaining |k| are O(N/H). Summing their uniform harmonic bound gives o((log N)/(log H)²)=o(1/log log H).

For the conditional conclusions use the established full-to-prefix endpoint transfer at a finite positive derivative, proved in 55e615e74b9ff8948a991a66d874e21dd58aac12. Uniformly for events depending on the bits through H, replacing R by R_H in a fixed rescaled interval changes the probability by o(1/H). That result uses the small mean of the independent post-H tail, the finite upper density at x, and the derivative to control endpoint collars. Apply (1) or (2) to the prefix event with W_s or J₀ below a fixed multiple of its displayed threshold; use the bound for C≥sup_{t∈I}|t|. Its normalized weight tends to zero. The full conditioned denominator is asymptotic to F'(x)|I|/H, completing the assertion.
