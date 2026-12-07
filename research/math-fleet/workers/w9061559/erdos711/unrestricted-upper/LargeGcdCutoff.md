# Scale-independent matching with few large common divisors

Written theorem; no Lean or official verdict. This sharpens the bounded prime-reuse case in LimitedPrimeOverlap.md when many periods share small factors but few pairs have a large gcd. It does not solve the unrestricted root.

Let D consist of m distinct positive integer steps in (X/2,X]. Fix an integer G≥1. Suppose each step has gcd > G with at most Δ other steps of D. Put T(G)=max_{1≤h≤G} τ(h), H_G=Σ_{1≤h≤G}1/h, and F=1+Δ+G²/m. Then an absolute C suffices for arbitrary independent integer starts and a system of distinct representatives whenever the common row length satisfies

    k ≥ C [ (F m T(G) H_G)^(1/3) + sqrt(F(Δ+1)) ].

The scale X does not occur. One can also take the minimum with the trivial threshold m (each row has at least m sites). In particular if G is fixed and Δ is bounded, the threshold is O(m^(1/3)), even if a prime divides every step. If Δ=0 and G≤sqrt(m), the bound is m^(1/3+o(1)) with absolute implied constants in the subpower factor, however large X/m is.

## Proof

Take a Hall-deficient subfamily E of r rows, r≤m. Use the greatest even L≤k and the folding modulo XL in UnboundedProgressionExpansion.md; it puts all L consecutive sites per row into [0,2XL), with union s<2r. A deficient subfamily must have k<r, because even a single original row has k distinct sites. Thus L≤r. Assume L exceeds the fixed absolute cutoff of the midpoint proof, by increasing C.

For actual two-site multiplicities, the diagonal row term is at most rL². As in UniformFourThirds.md, an ordered pair of different rows e,f contributes at most 128(L/X)² gcd(e,f)² to the factorial second moment, since the span is 2XL. The gcd-square sum has the cutoff bound

    Σ_{e≠f in E} gcd(e,f)² ≤ r(r−1)G² + r Δ X².

Every step has at most Δ heavy partners, even in a subfamily. Therefore the actual two-site second moment is O(r L² F): indeed rG²/X²≤G²/m since X≥m and r≤m. The usual midpoint pruning from UniformFourThirds.md can use multiplicity cutoff an absolute constant times F, rather than the divisor average. The degree cutoff rL/(256s) is at least L/512. A positive proportion of the ordered same-parity pairs remain after removing triples through low-degree sites and high actual two-site multiplicity. A second row through the endpoint supplies ≫L choices, and each image (d,x,w) has O(F) preimages. The Cauchy congruence estimate therefore gives rL³≪F E(V), in the notation of the earlier proof.

The complementary-divisor argument for span 2XL, keeping its cutoff b≤4L, bounds E(V) by O(r² + B), where

    B=Σ_{e,f in E} Σ_{b|e, b≤4L} gcd(b,f)/b.

The factor (s/r)² in the two endpoint averages is <4. We bound B without reference to X. For a light ordered pair e≠f with gcd h≤G, the contribution of b≤G is at most

    Σ_{b≤G} gcd(b,h)/b
      = Σ_{g|h, g≤G} (φ(g)/g) H_floor(G/g)
      ≤ T(G) H_G.

The equality is the elementary divisor expansion of gcd. We enlarged the sum by dropping b|e; on divisors of e, gcd(b,f)=gcd(b,h).

For any b>G, at most Δ+1 steps of E can be divisible by b, because any two such steps are heavy partners. Fix f and sum the remaining large-b terms of all light pairs. For each b the contribution is at most (Δ+1)G/b ≤ Δ+1. Thus these terms total at most 4rL(Δ+1). Finally the diagonal and heavy ordered pairs number at most r(Δ+1), and their entire inner sums are each at most 4L, since gcd(b,f)≤b. Hence

    B ≤ r(r−1) T(G) H_G + 8rL(Δ+1).

Combining the midpoint and energy bounds and dividing by r gives

    L³ ≪ F [m T(G) H_G + L(Δ+1)].

At least one term on the right must dominate a fixed fraction of L³, so either L≪(FmT(G)H_G)^(1/3) or L≪sqrt(F(Δ+1)). Since L≥k−1, the asserted sufficiently large absolute C contradicts both. Hall proves the claim. For G≤sqrt(m) and Δ=0, F≤2, H_G≪log(2m), and the elementary divisor bound in SparsePeriodSets.md implies T(G)=exp(O(log(2m)/loglog(3m))) after adjusting bounded cases.

## Scope and check

The G cutoff distinguishes small common factors from rare large gcds; e.g. all periods can be twice distinct odd primes, which makes the earlier maximal prime reuse parameter equal to m. This result is not an improvement on the unrestricted 4/3 exponent and does not apply to an arbitrary dense band with Δ small without proof. The exact finite audit checks the two-site second moment, the large-gcd cutoff, large-divisor reuse, and the endpoint bound with rational arithmetic on folded progressions. It includes a false reuse-parameter control. The audit does not verify the midpoint theorem in Lean. Its result is in LargeGcdCutoff-receipt.json and source in check_large_gcd_cutoff.js.
