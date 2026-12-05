# A Mersenne terminal in a prime-power cyclotomic part

Let n be unitary perfect, with 53 its unique repeated odd prime and v₂(n)=2m for m odd. Write e=v₅₃(n). Count prime factors with multiplicity using Ω(1)=0. Then

    Ω(m) ≤ 2e+2.

At the first surviving level e=262144, the stronger conclusion **τ(m)≤13** holds for every m. If m has at least two distinct prime factors then τ(m)≤12. If m=qᵇ is a prime power, then b≤12, and b≤6 when q≡1 (mod 3). In the first three basic core profiles these two bounds improve to 10 and 5, respectively. There is no restriction to a bounded range of prime bases in these statements. They do not bound the sizes of the remaining prime bases.

## What an allocation with no factor of 53 forces

Use the ordinary-prime supplier partition of [the binary seed](CYCLOTOMIC-SUPPLIERS.md). Its construction requires 53∤4ᵐ+1, which holds here by the canonical obstruction at 13. The binary factor forces 5, its ordinary successor is 3, and S₁={5,3} has weight 8/5. The ordinary weight of all other prime factors together is strictly less than 5/4. The contradictions from 25∣4⁵+1, 29∣4⁷+1 and 37∣4⁹+1 respectively give 5∤m, 7∤m and 9∤m. For the last one, the successors 37→19→5 would duplicate the binary seed's occurrence of 5.

Take any prime q≥11 and j≥1 such that qʲ∣m. Put s=q^(j−1) and X=4ˢ. For d=qʲ the denominator of the normalized cyclotomic part is explicit:

    C_d = (X^q+1)/(X+1),
    R_d = C_d/X^(q−1) = (1+X^(−q))/(1+X^(−1)).

Suppose its supplier set S has T_d=0. The product W(S)R_d is an integral power of 2, allowing negative exponents. Since 4/5<R_d<1 and 1≤W(S)<5/4, it equals 1. Thus W(S)=(1+1/X)/(1+X^(−q)), the binary valuation sum K_d equals 2s(q−1), and every p∈S satisfies 1/p≤W(S)−1<1/X. In particular S is nonempty and all its primes exceed X.

Choose the least prime r in S. It has no ordinary child, as any such child would be smaller. Every terminal t in S has t+1=2^v: its numerator has neither an ordinary factor nor a factor of 53. As t is prime, v is prime, and it is odd because t>X≥4. Write r=2^u−1. Different terminals have different odd exponents, all at least u.

For each nonterminal choose one child. Uniqueness of the supplier makes the chosen children distinct. This partitions S into decreasing paths, one for each terminal. If p is the parent of t then p−1≥2(t−1). Summing along a path ending at t gives a sum of 1/(p+1) strictly below 2/(t−1). In increasing order the ith terminal, starting at index zero, has exponent at least u+2i. Since 2^(u+2i)−2≥4^i(2^u−2), the total over all paths satisfies

    (1−X^(1−q))/(X+1) = 1−1/W(S)
      ≤ Σ_{p∈S} 1/(p+1) < 8/[3(2^u−2)].

Here 1−∏(1−x)≤Σx for x∈[0,1], and the terminal sum is bounded by the geometric series of ratio 1/4. The numerator 1−X^(1−q) is at least 63/64 since X≥4 and q≥11. Consequently

    2^u < 2+(512/189)(X+1) < 4X.

The last comparison holds already at X=4, with the difference increasing thereafter. Combining X<2^u<4X with X=2^(2s) determines **u=2s+1**. Thus an uncharged part at d=qʲ forces the **specific** Mersenne prime 2^(2q^(j−1)+1)−1 to divide n and belong to that part. In particular 2q^(j−1)+1 must itself be prime.

The canonical predecessor reduction contains the global simple-prime path estimate `path_bound` and the Mersenne estimate `mersenne_bound` in `reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean`. Applying the estimates inside one cyclotomic part with its exact rational product singles out the integer exponent above.

## Counting all prime factors of the binary half-exponent

When j≥2 and s≡1 (mod 3), the proposed exponent 2s+1 is a multiple of three larger than three. Hence T_d≥1. For q≡1 (mod 3), every j≥2 has this property. For q≡2 (mod 3), it holds whenever j−1 is even. At j=1, every uncharged prime-base part would contain the same terminal 7. Since the parts are disjoint, at most one such singleton index can be uncharged. When 3∣m, S₃={13,7} is that uncharged part and v₃(m)=1.

For each q≥11 dividing m put b_q=v_q(m), and let c_q count its charged prime-power parts (qʲ, 1≤j≤b_q, T_d≥1). If its first part is charged then c_q≥1+⌊(b_q−1)/2⌋, giving b_q≤2c_q. Without that initial charge b_q≤2c_q+2. At most one such exception can occur. The sums of positive T_d over disjoint parts are at most e. Thus Ω(m)≤2e+2 if 3∤m; if 3∣m this argument gives Ω(m)≤2e+1, including its single factor 3.

## The remaining prime-power case at e=262144

For m=qᵇ with q≥11, process the single squarefree part d=q with the exact component allocation of [COMPONENT-ALLOCATIONS.md](COMPONENT-ALLOCATIONS.md). Consider only the additionally charged parts qʲ, j≥2. For these parts s≥11 and 1/Q≤R_d<1 for Q=3932160/3932159, by the explicit formula above and 1+4^(−11)≤Q. For an assigned subset B of the small components, the dyadic multiple y=R_d W(S) satisfies

    W(B)/Q ≤ y ≤ W(B)U,      W(S)/W(B) ≥ y/W(B),      T_d ≥ 1.

Use the same two budgets and disjoint masks with this extra type of part. Omission of all uncharged parts relaxes the inequalities. The exact finite check gives:

| Extra primes in the basic core | Maximum additionally charged parts | Minimum total exponent at that maximum |
|---|---:|---:|
| 3301,8191,16381,26407 | 4 | 194807 |
| 3391,6781,13567,53887 | 4 | 185262 |
| 3391,8191,13567,16381 | 4 | 243914 |
| 3391,8191,13567,27127 | 5 | 185964 |

The next additional part exhausts all states in every row. Therefore b−1≤5 if q≡1 (mod 3), and ⌊(b−1)/2⌋≤5 otherwise. This gives b≤6 and b≤12, respectively. For 3 or m=1 the conclusion is immediate. For a<64 it follows from m<32. For larger a the four basic core cases cover the possibilities. The previously proved bound of 12 divisors for a composite m with two or more prime bases completes the bound τ(m)≤13 for arbitrary m.

Run `python3 verify_component_masks.py --prime-powers` and `node replay_component_masks.mjs --prime-powers` and compare each output to `prime-power-costs.json`. Both independent computations agree byte for byte. The Mersenne terminal argument and the bound on Ω(m) use no computational table. The full statements in this note have not yet received a Lean kernel verdict.
