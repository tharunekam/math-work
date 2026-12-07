# Exact mean at a power-sized distance below the square root

Let S be the distinct eligible shifts of A154258, with A(x)=B(log x)²+O(log x), B=4/(9(log φ)²). At n count each odd composite residual r=n−h≥3 with h∈S once if its least prime factor is at least √n−λ n^γ, where λ>0 is fixed. Let I(X) be the sum of these counts for 5≤n≤X. For every fixed 1/15<γ<1/2,

    I(X) ∼ 2λ B(1+2γ) X^(1/2+γ).

This is a count of pairs (input, distinct residual). There is also an unconditional order-of-magnitude result for **distinct inputs** throughout 0<γ<1/4, given below. The results supply information on false positives of the sieve for the canonical tail, whose prime-existence assertion is still open.

## The prime-pair mean

Put α=2γ, Y=√X. For fixed K>0 and 2/15<α<1,

    Σ_{p≤Y prime} (log p)² #{q prime : p<q≤p+Kp^α}
       ∼ K Y^(1+α)/(1+α).

Here is the required uniformity at prime starting points. For Z≤x≤2Z and H a fixed positive multiple of Z^α, Guth and Maynard, Corollary 1.4, give π(x+H)−π(x)∼H/log Z except for O(Z exp(−(log Z)^(1/4))) integer starts (changing the constant in the exponent is harmless). This holds when 2/15<α<0.98. The exceptional count multiplied even by the trivial bound H+1 is o(ZH/log²Z), so deleting the exceptional starts among the primes is legitimate. For 0.98≤α<1 instead subdivide H into equal intervals of length comparable to Z^0.9 and apply their all-start Corollary 1.3 in each. The error remains o(H/log Z).

On any fixed subinterval [uY,vY] of (0,Y] with v≤2u, freeze Kp^α between K(uY)^α and K(vY)^α. For fixed H at either endpoint the preceding estimate and the prime number theorem give the unweighted pair count (v−u)YH/(log Y)² times 1+o(1). The logarithmic weight is (1+o(1))(log Y)² on this subinterval. Refining a partition of [δ,1] therefore gives the Riemann integral K∫_δ¹ t^α dt. The intervals below δY contribute O((δY)^(1+α)) by the same upper bound on successive dyadic blocks, including a bounded initial range. Let δ decrease to zero to obtain the formula.

## Counting residuals

Every sufficiently large surviving composite is pq with primes p≤q and p∼√n, since p≥√n−λn^γ and p³>n eventually. The diagonal p=q contributes O(Y log Y): there are at most A(O(p^(1+α)))≪log²p eligible shifts for that square. The upper constraint n≤X implies p≤Y.

For fixed 0<η<λ, all sufficiently large surviving n give q−p≤(2λ+η)p^α and h≤(2λ+η)p^(1+α). Indeed n−p²≤λn^γ(√n+p)=(2λ+o(1))p^(1+α), and n−p²=p(q−p)+h. Conversely if q−p≤(2λ−2η)p^α and h≤ηp^(1+α), then

    √(pq+h)−p ≤ (p(q−p)+h)/(2p) ≤ (λ−η/2)p^α ≤ λ(pq+h)^γ.

For the lower bound take p≤(1−δ)Y so n≤X for all sufficiently large X. The upper and lower shift cutoffs both have A-value asymptotic to B(1+α)²(log p)², because their constants are fixed and positive. Each triple (p,q,h) with p<q determines a unique incidence (pq+h,pq) by factorization. Apply the prime-pair mean with K=2λ+η and K=2λ−2η at the two endpoints. Let δ,η decrease to zero. This yields B(1+α)²·2λ/(1+α)·Y^(1+α), as claimed.

## Distinct inputs for smaller growing widths

Fix σ>0. On X≤n≤2X, use a constant width D with D/log Y→∞ and D≤Y^(1/2−σ). The number of distinct inputs that admit a surviving **nonsquare** is bounded above and below by positive multiples of DY. Constants may depend on σ. In particular for d(n)=λn^γ and 0<γ<1/4 this is of order X^(1/2+γ) on every such dyadic interval and cumulatively through X.

The upper bound is the [two-prime sieve count](LOGARITHMIC-GAPS.md). For the lower bound choose exponents

    1−2σ < c < d < a < b < 1,   c>0.

Consider the shifts F_s+F_t² with Y^a≤F_s≤Y^b and Y^c≤F_t²≤Y^d; restrict s≡1 modulo 3 so the ordinary Fibonacci value is odd. All indices are at least two for large Y. Binet's formula gives ≫_σ(log Y)² such index pairs. Different ordinary values in this range are separated by ≫Y^a, while square terms are O(Y^d). Within one ordinary value, distinct squared terms are separated by ≫Y^c. Consequently all chosen shifts are distinct, bounded by o(Y), and spaced farther apart than D² for large Y.

Partition [1.1Y,1.2Y] into intervals of length at most D as in the logarithmic-threshold proof. The prime number theorem and the bin occupancy inequality give ≫DY/(log Y)² prime pairs p<q with q−p≤D. All chosen shifts h give X≤pq+h≤2X and √(pq+h)−p≤D. We claim all these triples have different **inputs**. Put k=(p+q)/2 and v=(q−p)/2, both integers, so n=k²+h−v². Since D²=o(Y) and h=o(Y), n differs from k² by o(Y) uniformly. The consecutive integer squares with k in [1.1Y,1.2Y] are separated by more than 2Y, so n determines k. For a fixed k the possible shifts h are separated by more than D², whereas 0≤v²≤D²/4. It follows that n determines h, then v, then p,q. Multiplying the pair count by the number of shifts now counts distinct inputs. For the input-dependent width λn^γ use its endpoint bounds on each dyadic interval. Summing the upper bounds over smaller dyadic intervals is a convergent geometric sum relative to the last scale.

Larry Guth and James Maynard, *New large value estimates for Dirichlet polynomials*, Corollaries 1.3 and 1.4. [Paper](https://arxiv.org/html/2405.20552v2)
