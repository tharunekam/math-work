# Decimal-adic triangular output indices

Let E be the decimal-adic closure of the adjacent-digit differences D(T(n)) of ordinary triangular inputs. Let f(c)=T(2c)=2c²+c and F={c in the decimal integers : f(c) belongs to E}. Distances are 10^(−k) at the first difference after k equal low digits. Write S(k) for the number of residues of E modulo 10ᵏ and K(k) for the number of residues of F. Both sets admit the same Hausdorff and box dimension log₁₀ρ, approximately 0.9519421077601, and both have positive finite Hausdorff measure in that dimension. Here ρ is the Perron root of the 31-state transfer matrix M in LANGUAGE.md.

The limit of K(k)/S(k) exists. For every k≥178 it lies in the interval

    1.114606536041636097 ≤ K(k)/S(k) ≤ 1.114611260953574670.

At k=10 there are 5,127,081,843 admissible even-index parameters c modulo 10¹⁰ and 4,610,894,796 distinct admissible output residues. The ordinary triangular index j has two charts, j=2c and j=−2c−1, with identical triangular values. Thus exactly 2K(k) classes modulo 2·10ᵏ satisfy the local test on j. These counts describe decimal-adic completions and finite congruences. Infinitely many ordinary pairs with exactly equal triangular output is a further open condition.

## Every counted index extends

At precision k it suffices to count c modulo 10ᵏ with f(c) among the S(k) admissible output words. Here is a proof that every such class extends to a point of F. Fix its 5-adic component c₅ in any way compatible with the class, and let y₅=f(c₅). Realize the admissible low output word by a walk of k edges on input digits whose units digit is good (0, 1, 5 or 6, after reflection if needed). From any current top input digit, every possible difference 0 through 4 can be appended above the existing word: at least one of the two directions has room for that step. At width m choose the next difference from 0 through 4 so the new output agrees with y₅ modulo 5^(m+1). The coefficient of the new digit, 10ᵐ/5ᵐ=2ᵐ, is invertible modulo 5. The resulting output y belongs to E since every one of its suffixes is realizable by an ordinary triangular input. Over the 2-adic integers f is bijective: reducing modulo 2 gives the identity and its derivative is odd at every lift. Its unique 2-adic root c₂ for y has the initially prescribed k low binary digits. Combining c₂ and c₅ gives the required c in F.

A residue y at precision k has zero index preimages if the first nonzero 5-adic digit of 8y+1 has odd valuation or nonsquare leading unit. If its valuation is 2h<k with square leading unit, the number is 2·5ʰ. If 8y+1=0 modulo 5ᵏ, the number is 5^floor(k/2). Over the 5-adic part this follows from (4c+1)²=8f(c)+1 by dividing out the even valuation and lifting the two unit roots. The 2-adic part contributes one. Summing these multiplicities over all accepted output words gives K(k).

## Uniform tail and existence of the limit

Use b for the accepting column and let R(j) count physical length-j words with any final nonempty mask. For d=2H even, let Ld(s) be the sum of the stable multiplicities of the accepted d-digit suffixes starting at mask s, excluding singular residues. Let E_d count all accepted singular d-digit tails from the full starting mask. A singular tail at depth m≥d has a d-digit terminal subword counted by E_d: the input walk on its terminal subword still ends in a good digit. Each d-digit subword has exactly 2^(m−d) extensions satisfying the singular congruence at precision m before any digit-walk restriction. Thus the number of admissible length-k words singular at precision m is at most R(k−m)·E_d·2^(m−d).

For any m≤k, S(k) is at least R(k−m)·min_s(Mᵐb)(s), with the minimum over nonempty masks. Choose v=M^120 b and the rational lower growth bound α=8.952454197616700. Put B=min_s((Mᵈb)(s)/v(s))·min_s v(s). The integer growth certificate gives min_s(Mᵐb)(s)≥Bα^(m−d) for m≥d. The stable contribution at valuation 2h≥d divided by S(k) is therefore at most 2·E_d·5ᴴ/B times (20/α²)^(h−H). The remaining singular contribution at full precision k divided by S(k) is at most E_d·5ᴴ/B: for k−d even it is bounded by a power of 20/α², and for k−d odd it has the additional factor 2/α<1. Hence for every k≥d the normalized error after retaining Ld is at most

    (E_d · 5ᴴ / B) · (1 + 2/(1−20/α²)).

This error tends to zero as d tends to infinity through even integers: E_d≤2ᵈ and B grows at least as a fixed positive constant times αᵈ. At each fixed d the normalized stable count converges by primitivity of M. Squeezing by these uniform errors proves convergence of K(k)/S(k). For the numerical enclosure use d=18. After 160 further matrix steps, the minimum and maximum component ratios of M^160 Ld to M^160 Mᵈb bound all later stable ratios. The C++ enumeration by residue classes and the Python recursion by singular lifts independently calculate all 32 boundary entries.

## Dimension and measure

Since S(k) is bounded above by a fixed constant times ρᵏ, the uniform ratio bound gives K(k)=O(ρᵏ). The level-k covers of F imply finite Hausdorff measure at dimension log₁₀ρ and upper box dimension at most that value. Conversely, the part of E ending in digit 1 has positive Hausdorff measure at this dimension by the cylinder construction in LANGUAGE.md. The inverse branch f: {c≡3 mod 10} → {y≡1 mod 10} is an isometry onto that cylinder. The difference f(c)−f(c′)=(c−c′)(2c+2c′+1) retains both its 2-adic and 5-adic orders there, and the unit derivative lifts every digit. Its preimage inside F therefore has positive Hausdorff measure. This yields the matching Hausdorff and box lower bounds.


## Fibers of the output index

On a fiber with prescribed c₅, the map from the 2-adic index coordinate c₂ to the output coordinate y₂ is an isometry. Its difference factor 2(c₂+c₂′)+1 is odd, and the map is onto the 2-adic integers. Hence the slice of F above any c₅ has the same Hausdorff dimension as the slice of E with 5-adic output t=f(c₅). The distinct-output transfer certificate in ../valuation/FIBER.md gives a uniform lower bound log₁₀(17/10) for all these slices: start with the single input units digit 0 and use the verified positive initial weight at every prescribed remaining target. Such finite input prefixes have nonsingular triangular lifts at every precision. The upper bound on each slice is log₁₀2, the dimension of the whole 2-adic coordinate with this metric.
