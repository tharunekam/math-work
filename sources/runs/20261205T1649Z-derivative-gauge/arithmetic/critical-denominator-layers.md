# Successive reduced denominators in a critical prime window at a rational centre

Fix a rational x=a/b in (0,1) in lowest terms, positive constants A<B, and a bounded interval I. Write H=Q² and V(H)=∏_{q≤H, prime}(1−1/q). Consider each pair of a squarefree m and a prime p∈[AQ,BQ], p∤m, satisfying

    t=H[(φ(m)/m)(1−1/p)−x] ∈ I.

Assign weight w=H V(H)/[φ(m)(p−1)]. This is the normalized, finite-prefix odds weight in the isolated-critical-prime sum. Any additional restrictions on the pairs are allowed. For the one-layer bound only, suppose also P⁺(m)≤C₀Q for a fixed C₀>0; in particular this includes every quarter-smooth cutoff in the W28 criterion. All assertions below are unconditional in the ordinary Bernoulli model. They assert no existence or nonexistence of a positive derivative.

Start with m₀=m and c₀/d₀=φ(m)/m in lowest terms. Recursively let

    Jᵢ=gcd(cᵢ,φ(dᵢ)),    mᵢ₊₁=mᵢ/dᵢ,
    cᵢ₊₁=cᵢ/Jᵢ,          dᵢ₊₁=φ(dᵢ)/Jᵢ.

At mᵢ=1 these formulas give cᵢ=dᵢ=Jᵢ=1 forever. Define
W_s=∏_{0≤i<s} Jᵢ^(s−i). For fixed s≥2,

    ∑ w/W_s ≪_{x,A,B,I,s} Q^(1−s)/(log Q)³.                       (1)

For s=1 with P⁺(m)≤C₀Q, the endpoint is

    ∑ w/J₀ ≪_{x,A,B,I,C₀} 1/(log Q log log Q).                    (2)

The sums include every reduced defect and every rank. In particular, the entire contribution from J₀²J₁≤η(Q)Q(log Q)³ tends to zero for any η(Q)→0. Likewise the contribution from J₀≤η(Q)log Q log log Q tends to zero under the first-layer smoothness assumption. Both estimates permit arbitrary cancellation gcd(m,φ(m)). At x=3/4 this applies directly to each signed window of the quarter-smooth parent criterion. It also applies at attained rational centres since the selected critical prime approaches those centres from parents strictly above them.

## Denominator arithmetic

For any squarefree n its reduced Euler denominator d=n/gcd(n,φ(n)) divides n. Since n/d and d are coprime, if c/d=φ(n)/n then

    φ(n/d)/(n/d) = c/φ(d).

Reducing on the right gives exactly the displayed recursion. Thus cᵢ/dᵢ is the reduced Euler ratio of the squarefree remaining label mᵢ. Also gcd(dᵢ,φ(dᵢ))=1 because any prime remaining in the reduced denominator of a squarefree n does not divide φ(n). Each step with mᵢ>1 has dᵢ>1 and strictly decreases the label. Put g=gcd(m,φ(m))=m₁. The product d₁⋯d_s divides g for every s, and d_j≥c_j=c₀/(J₀⋯J_{j−1}) for j≥1. Hence

    g W_s ≥ c₀^s.                                                     (3)

## Counting primes for each reduced defect

For all sufficiently large Q the parent offset is

    c₀/d₀ − x = (x+pt/Q²)/(p−1) ≍ 1/Q > 0.

Set k=b c₀−a d₀>0 and Δ=p k−b c₀. Then d₀≍kQ, c₀≍kQ, |Δ|=|b d₀ p t|/Q²≪k, and Δ=(p−1)k−a d₀. Since gcd(k,d₀)=gcd(b,d₀)≤b, the common divisor gcd(k,Δ)=gcd(k,a d₀) is at most ab. There are O_{x,A,B,I}(φ(k)) possible signed integers Δ for fixed k. Indeed partition by h=gcd(Δ,k)≤ab, and count the integers Δ/h coprime to k/h in O(1) intervals of length k/h; φ(k/h)≤φ(k). This also covers Δ=0 when k≤ab.

Let r=ω(m). Every ordered Euler prefix for m is at least the final parent ratio, hence exceeds x. The W28 sharp rational gap gives x/[(a+1)^(2^r)−1]≤c₀/d₀−x, so 2^r≫_x log Q. All but at most one prime factor of m are odd; also v₂(g)≤1 since m is squarefree. It follows that v₂(c₀)≥r−2. A common power of 2, M≍log Q, therefore divides b c₀ throughout this family: take the largest power of 2 below a sufficiently small fixed multiple of log Q. The squarefree d₀ has v₂(d₀)≤1, and for Q large this gives v₂(k)=v₂(a d₀)≤v₂(a)+1 by k=b c₀−a d₀. With t₂=v₂(k), any possible Δ satisfies v₂(Δ)=t₂ since p is odd and M divides pk−Δ. This excludes Δ=0 in the large-Q count. Dividing pk≡Δ modulo M by 2^t₂ prescribes one reduced residue class for p modulo M/2^t₂≍log Q. The Brun–Titchmarsh inequality bounds its population in [AQ,BQ] by O(Q/(log Q)²). Endpoints may be absorbed by enlarging the interval by a fixed amount.

Once p,k,Δ are fixed, c₀=(pk−Δ)/b and d₀=((p−1)k−Δ)/a are forced. A reduced Euler ratio has at most one squarefree label: after cancelling common support of two purported labels, the largest remaining prime divides only one denominator and none of the numerators. Thus the number of possible pairs for this k is O(φ(k)Q/(log Q)²). Finally V(Q²)≪1/log Q by Mertens, and φ(m)=gc₀, so w≪1/(g k log Q).

From (3), w/W_s≪1/[k^(s+1)Q^s log Q]. Sum the preceding pair count over k. The convergent series ∑_{k≥1}φ(k)/k^(s+1) for s≥2 establishes (1). Its proof never needs an upper bound on the largest prime in m.

## The first layer and large labels

Let Y=(1+C₀)Q, u=log log Q/log Y, and M*=exp(4 log Y log Q/log log Q). A Rankin bound for the parent odds gives

    ∑_{m>M*, P⁺(m)≤C₀Q, squarefree} 1/φ(m)
       ≤ (M*)^(−u) ∏_{q≤Y, prime}(1+q^u/(q−1))
       ≤ Q^(−3+o(1)).

For the last step, convexity on 0≤z≤log Y gives exp(uz)−1≤(log Q−1)z/log Y. The logarithm of the product is bounded by ∑1/(q−1)+[(log Q−1)/log Y]∑log(q)/(q−1)=(1+o(1))log Q, by the standard Mertens prime sums. For each m that can hit the window the permissible primes p obey |p−b c₀/k|≤C, by t=Q²k(p−b c₀/k)/(b d₀p) and d₀≍kQ. Hence at most O(1) critical primes per label occur, and the tail with m>M* has total normalized weight O(Q^(−2+o(1))). The same bounds its reciprocal moment.

For m≤M* one has k≪d₀/Q≤M*/Q. The preceding s=1 count through k≪M*/Q therefore bounds ∑ w/J₀ by O((log M*)/(log Q)³)=O(1/(log Q log log Q)). This proves (2).

## Verification and references

The finite regression computes φ directly for all 16,384 squarefree labels with prime factors at most 43, including 8,191 with even g. At each step it independently reduces φ(mᵢ)/mᵢ and compares with the recursion. It checks (3) at five depths per label, 81,920 comparisons in total. The deepest actual chain in this range has length four. Run `node check-critical-denominator-layers.js`.

* check-critical-denominator-layers.js: 9381cfafe1e3a6ff1558a336c53241ab93401ad8
* check-critical-denominator-layers.json: e2782b811f8db99a8f42bfb1b1ad86dcd1e36115
* The fixed-x=3/4 two-adic count and prior high-cancellation estimate are in Git blob f181503a181c06ad2495e3536120628c1181c855. The all-rank fixed-small-defect computation is 02f76da8d1c038a33cda0c81aa23b4d499bff047.
* The sharp rational separation is in research/math-fleet/workers/w28/runs/20261205T1649Z-derivative-gauge/sharp-rational-gap.md. For the residue-class prime count see Montgomery and Vaughan, “The large sieve,” Mathematika 20 (1973), Theorem 2.
