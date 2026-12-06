# Two large local orders in an odd quartic witness

Let odd k>1 satisfy the base-three Fermat congruence for N=k⁴+1, and write M=N/2. For each prime q dividing M put e(q)=ord_q(3). Order multiplicities in the two bounds below are counted by distinct primes q. If two primes tie for the largest order, both occupy a position.

Write C(B) for the product of the eligible parts of Φ_e(3) over e≤B coprime to six. An eligible prime power has q≡1 modulo 24 and q∤e. The odd-order argument in the parent directory shows that for q^v exactly dividing M the full power divides Φ_{e(q)}(3). In particular a given eligible prime occurs at its unique primitive order. Put C(B)=1 if the eligible part is empty.

There are at least two distinct odd prime factors. Otherwise M=q^v. The order e=e(q)>1 divides both q−1 and k⁴, giving q^v≡1 and 2q^v≡1 modulo e, an impossibility. The case M=1 would give k=1.

Let B₁ and B₂ denote the largest and second-largest local orders. Then

    M divides C(B₁),
    M ≤ C(B₂) · (3^(2 C(B₂)−1)−1).

For the second assertion choose one prime q of largest order, write Q=q^v and A=M/Q. All prime powers in A divide C(B₂), so A≤C(B₂). Since Q≡1 modulo e(q) and 2AQ−1=k⁴ is divisible by e(q), the positive integer e(q) divides 2A−1. Hence Q divides 3^e(q)−1 and Q≤3^(2A−1)−1. Both bounds hold without any restriction on the number of prime factors. In particular, bounding the second-largest local order leaves only finitely many odd candidates, even when the largest order is unrestricted.

There are explicit asymptotic consequences as k tends to infinity through odd witnesses. With natural logarithms,

    B₁ ≥ (1−o(1)) sqrt(8π² log k / (3 log 3)),
    B₂ ≥ (1−o(1)) sqrt(2π² log log k / (3 log 3)).

Indeed log Φ_e(3)=φ(e) log 3+O(1) uniformly in e. Möbius inversion gives an error bounded by the convergent sum of −log(1−3^(−a)) for a≥1. Also

    Σ_{e≤B, gcd(e,6)=1} φ(e) = 3 B²/(2π²) + O(B log B).

To see this, use φ(e)=Σ_{d|e} μ(d)e/d. After putting e=dt, the inner sum of t up to B/d with gcd(t,6)=1 is (B/d)²/6+O(B/d+1). The outer sum of μ(d)/d² over d coprime to 6 tends to (1/ζ(2))/((1−2⁻²)(1−3⁻²))=9/π². The tail contributes O(B) and the summed elementary errors are O(B log B). This proves log C(B)≤(3 log 3/(2π²))B²+O(B log B). The first inequality now follows from log M=4 log k+O(1). The second follows from log log k≤log C(B₂)+O(1) in the second finite bound. These are necessary conditions for the registered existence question.
