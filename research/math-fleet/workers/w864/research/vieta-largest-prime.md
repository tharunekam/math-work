# Largest prime in a base with two shifted factors

Suppose k>1 and k⁴+1 factors as (1+kA)(1+kB) with A,B positive integers. Every prime ℓ|k satisfies

    ℓ⁷ ≤ k⁴.

In particular if k=uℓ, then ℓ³≤u⁴. This applies to the factors before any primality or base-3 condition.

By the Vieta descent in fixed-even-multipliers.md, k=g U_n for g≥2 and n≥2, where U₀=0, U₁=1 and U_{j+2}=g²U_{j+1}−U_j. Induction gives U_{j+1}≥3U_j for j≥1, with strict positivity there. Thus k≥g³. The addition identity U_{m+j+1}=U_{m+1}U_{j+1}−U_mU_j follows by the same recurrence in j on both sides, checking j=0,1.

If ℓ divides g or n=2 (when k=g³), the bound follows. For odd n=2m+1≥3 write x=U_{m+1}−U_m, y=U_{m+1}+U_m. The addition identity gives k=gxy, and 0<x≤y≤2x≤gx. Hence every prime of xy is at most y≤√k. For n=2m≥4 instead take x=U_m≥g² and y=U_{m+1}−U_{m−1}=g²x−2U_{m−1}. Here x≤y≤g²x, k=gxy and

    y³ ≤ g⁶x³ ≤ g⁴x⁴,   hence y⁷ ≤ (gxy)⁴.

These inequalities prove the claim in every case. A finite replay enumerated all 1,107 representations with k≤10⁹ and factored every k. The largest observed log(ℓ)/log(k) was 0.5714268998 at g=13, n=4, k=62744123, ℓ=28559. At n=4 the block g⁴−2 itself has asymptotic size k^(4/7). The argument requires no infinitude of prime blocks.

**Implications for the original Fermat question.** Suppose k=8ℓ with ℓ>16 prime and gcd(k⁴+1,3^4096−1)=1. Under a composite Fermat pass all prime factors of k⁴+1 are 1 modulo ℓ by the order argument, and 1 modulo 8 because k has order 8 modulo them. Hence all are 1 modulo k. The elementary factor-count lemma forces precisely two, which the bound ℓ³≤8⁴ rules out. This gives an unconditional gcd test for every such ℓ. In particular for a composite pass with D>1, D divides 3^4096−1 and ℓ divides D−1. There are finitely many such ℓ, and the full u=8 question is reduced to an effective finite set.

For u=6 in the prime interval of six-times-prime.md, when the corresponding gcd is one, a composite pass forces N=pq with both primes 1 modulo 8ℓ and not 1 modulo ℓ². If both are 1 modulo 3 they are both 1 modulo 6ℓ, contradicting ℓ³≤6⁴. Since pq≡1 modulo 3, they must both be 2 modulo 3. Their common order exponent divides gcd(p−1,q−1,1296ℓ⁴), which now divides 16ℓ. Thus the linear exponent 16ℓ is a necessary test on this branch. The original interval receipt using 1296ℓ remains valid.

The Lucas identities and power comparison have also been submitted as a separate auxiliary Lean declaration.
