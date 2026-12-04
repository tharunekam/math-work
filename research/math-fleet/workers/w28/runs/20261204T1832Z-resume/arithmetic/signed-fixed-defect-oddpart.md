# Signed addendum to the fixed-defect quadratic odd-part bound at 3/4

Let K be a fixed positive integer. Every solution of 4φ(m)−3m=−K, with z the odd part of φ(m), satisfies

    log(3m−K) ≪_K (1+log z)².

Consequently, for every 0<δ<1/2 the entire negative fixed-defect subseries with z≤exp((log m)^δ) has finitely many terms. The predecessor 50e1fabcfcec7e7b72535d6736e799efc11fd094 proves the positive fixed-defect and explicit defect-one bounds. This signed deduction leaves the complementary subseries open.

If 2|m, φ(m)/m≤1/2 gives m≤K; if 3|m, φ(m)/m≤2/3 gives m≤3K. It is enough to work with m>3K and gcd(m,6)=1, for which K is odd. First suppose m is squarefree. Write 4φ(m)=2^T z, L=log₂z and K₀=log₂K. For p|m put p−1=2^a h, H=log₂h; then ∑a=T−2 and ∑H=L. If z≤K, the number of non-Fermat factors is at most log₃K. The fixed bounded-non-Fermat gap from 3/4 applies to every such squarefree m, hence bounds m since φ(m)/m=3/4−K/(4m). This uses the Fermat-core paper e02b68c8e74668f6d0c61690bbcd553a800dda79, reviewed in 2661f50858f20f274470649e5934e97126f4b637.

For z>K declare p good if a>4(L+K₀+1)+2√(T H). Choose s nearest T/a, put r=T−as and note s≥1 and |r|≤a/2. The congruence 2^T z≡−K mod p together with 2^a h≡−1 gives divisibility by p of

    (−1)^s 2^r z + K h^s           if r≥0,
    (−1)^s z + K 2^(−r) h^s       if r<0.

The good-prime condition gives sH≤TH/a+H/2<a/4+L/2. As in the positive paper, the sums of the unsigned terms above are bounded respectively by 2^(a/2+L)+2^(K₀+a/4+L/2) and 2^L+2^(K₀+3a/4+L/2), each <2^a<p. Thus the appropriate integer vanishes. In this signed case s is odd. Oddness of z,K,h gives r=0 and z=K h^s. Therefore a/H=T/(L−K₀) for all good primes and h>1 there.

Let H_B and A_B be the sums of H and a over the remaining primes. Subtracting the good terms gives T(H_B−K₀)/(L−K₀)=2+A_B, so H_B−K₀≥log₂(1+1/K)=η>0 by integrality of 2^H_B. With C=4(L+K₀+1), the bad Fermat primes contribute at most 2C in a, since their distinct a are powers of two bounded by C. Each bad non-Fermat prime has a≤C+2√(TH) with H≥log₂3, so collectively they contribute at most (C+2√T)H_B. Since H_B≤(1+K₀/η)(H_B−K₀), division by H_B−K₀ gives

    T/(L−K₀) ≤ (2+2C)/η + (C+2√T)(1+K₀/η) ≪_K L+√T.

This proves T≪_K L² and the claimed logarithmic bound. For nonsquarefree m>3K put D=m/rad(m); D|K since φ(m)=Dφ(rad(m)). Then D is odd, the reduced squarefree defect is −K/D, and z=D·oddpart φ(rad(m)). Apply the squarefree result for the finitely many divisors D and absorb the bounded initial exceptions.

At 3/4 the absolute-weight logarithm log(8φ(m)/K) cannot vanish. Vanishing and 4φ(m)−3m=−K would give φ(m)/m=1/4, whose reduced denominator cannot divide the squarefree rad(m), whereas the product formula guarantees this divisibility for every totient ratio. The conclusion concerns genuine negative fixed defects and does not identify them with positive roots. This is an elementary paper argument relying on the identified Fermat-core theorem, without a Lean certificate.
