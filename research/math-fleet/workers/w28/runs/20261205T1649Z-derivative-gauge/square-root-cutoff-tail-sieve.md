# A local prime-tail upper bound through the square-root cutoff

Use the notation of euler-tail-integer-layers.md (c2c0dc3fb3b8278760133f0ec46ab78d59b5a577), with Z=Q(Y−Y_Q), J_p=Q log(p/(p−1))≤1, and λ=1/log Q. For 0<η≤1 put

    A(Q,η)=(η+1/Q)/log(2+Qη).

For each fixed positive integer k and c>0, uniformly for Q large, 0<η≤1, and z≥k−1+c,

    P(z≤Z<z+η) ≪_{k,c} A(Q,η) λ^{k−1} exp(−z/2).                  (1)

In particular, (1) only uses a prime upper sieve. It applies even below the fine scale for a prime number theorem asymptotic.

**The individual prime bound.** For t=2^{−j}, j≥0, and any interval I of length η, the odds of p>Q with J_p∈I∩(t/2,t] are O(A(Q,η)/t). On this dyad p≍Q/t and |dp/dJ|≍Q/t², so the candidate primes lie in an interval of length O(Qη/t²). The elementary upper-bound sieve for primes in an arbitrary interval of length L gives O((1+L)/log(2+L)); this is the interval form of Brun–Titchmarsh at modulus one, enlarged to the trivial small L range. The upper bound is increasing up to an absolute constant, so apply it at L=C Qη/t², even for an interval clipped at an endpoint. Weight each candidate by O(t/Q) and use log(2+C Qη/t²)≳log(2+Qη). This proves the stated bound uniformly. For any fixed δ>0, the actual total odds of the jumps J_p>δ are O_δ(λ) by the ordinary dyadic prime bound over the full band, without the window factor A.

For S_t=Σ_{J_p≤t} B_p J_p,
    
    E exp(s S_t/t) ≤ exp(C(exp(s)−1)/log(Q/t)),       s≥0,

by convexity, independence, and E S_t≪t/log(Q/t). In particular E exp(Z) is uniformly bounded. Fixed exponential tilts exp(Z/2) multiply the Bernoulli odds by exp(J_p/2)≤exp(1/2); under the normalized tilted law all the same small-jump and large-count estimates still apply, with a uniform constant in the exponent. These statements also follow by a finite truncation and monotone convergence.

**Iterating rarity without spending interval width repeatedly.** Fix a small dyadic δ<c/4. Call a jump large if J_p>δ, and let N count the large marks. If N≥k, remove one large mark by the exact odds identity. Conditional on the unconditioned retained configuration, the allowed p are restricted to an interval of J-length η, giving total candidate odds O_δ(A) by the individual bound. The retained configuration has at least k−1 large marks and total jump size at least z−1, so its probability is at most

    exp((1−z)/2) E[exp(Z/2) 1_{N≥k−1}]
       ≪_{k,δ} exp(−z/2) λ^{k−1}.

The last inequality uses the preceding normalized tilt and the factorial-moment bound on its O_δ(λ) sum of large-mark probabilities. If 1≤N≤k−1, the small jumps in the original hit supply at least c and they persist after the deletion. After the same odds bound the tilted expectation is at most O(λ^{c/(2δ)}) by exponential Markov applied to S_δ/δ with parameter (log log Q)/2. Choosing δ small absorbs the desired power.

Finally, if N=0, remove a mark from the largest occupied dyad (t/2,t], t≤δ. Its total available odds are O(A/t). Almost surely there is a marked prime since Σ_{p>Q}1/p diverges. The retained jumps are all at most t and sum to at least z−t≥c/2. This probability is bounded by exp((t−z)/2) times E[exp(Z/2)1_{S_t≥c/2}], which is O(exp(−z/2) λ^{c/(4t)}) by the same tilt and exponential Markov. Summing t^{-1}λ^{c/(4t)} over dyadic t≤δ gives O_{c,δ}(λ^{c/(4δ)}). Take c/(4δ)>k. This proves (1).

**Consequences at a fixed interior centre.** Suppose the full law in log coordinates has finite upper local density at y, so P(|Y−y|≤r)≤C_y r at all r>0 after adjusting the constant. Independence and P(Z≤1)→1 give P(|Q(y−Y_Q)|≤u)≤C'_y(u+1)/Q. Fix a nonempty bounded interval I, h>0 with Qh→0, and c>0. Conditional on Y_Q, the hit Y∈y+hI requires a window of η=|I|Qh at z=Q(y−Y_Q)+Qh inf I. On Q(y−Y_Q)≥k−1+c this z is at least k−1+c/2 for large Q. Partition these parent offsets into unit strips, use (1) and sum using the exponential weight and the prefix bound. This gives

    P(Y∈y+hI, Q(y−Y_Q)≥k−1+c)
       ≪_{k,c,I,y} [(h+Q^{−2})/log(2+hQ²)] (log Q)^{−(k−1)}.      (2)

For hQ²→∞, k=1 gives o(h), even if hQ² grows more slowly than every power of log Q. At h≍Q^{−2}, k=2 shows that the mass coming from offsets beyond 1+c is O_c(h/log Q). The same statement holds with the realized Z instead of the parent offset on the fine hit, by slightly decreasing c.

At h≍Q^{−2}, the fine hits carrying at least two post-Q marked primes with J_p>δ, for fixed δ>0, also have mass O_δ(h/log Q). For offsets bounded below use the N≥2 deletion proof, which gives O_δ(A λ exp(−z/2)) for any z≥−1, without requiring z≥1+c. For z<−1 the fine hit is impossible when Qh→0. Sum against the prefix bound as before. Thus at a centre with finite positive derivative, every subsequential conditional distribution of the scaled tail is supported on [0,1] at this cutoff; for each δ>0, at most one jump of size ≥δ is present with probability tending to one. This conclusion alone permits a random single candidate prime and a component at zero. It does not decide the existence of a finite positive derivative.

**Prime upper sieve.** See the Brun–Titchmarsh theorem for primes in short intervals (arithmetic progression modulus one), e.g. H. L. Montgomery and R. C. Vaughan, "The large sieve", Mathematika 20 (1973), 119–134, DOI 10.1112/S0025579300004708. Only the upper bound with an absolute multiplicative constant is used.