# Whole prescribed pair-sum patterns in dense ordinary B₃ extensions

Let F⊂ℕ be any finite ordinary B₃ set and S⊂ℤ any nonempty finite pattern. Write Δ⁺F and Δ⁺S for their positive differences. The necessary and sufficient condition is

    Δ⁺F ∩ Δ⁺S = ∅.

When it holds, for every sufficiently large prime p one can append a block E of at least (p−1)/2 sites in [60000p³,70000p³] to F. The union is ordinary B₃, and at least η_(F,S)p translates of S occur in the strict pair sums of E. Every position of every copy uses two different sites, and all these pairs across all positions and copies are vertex-disjoint. The cubic block constant is absolute, while η may depend on F and S. This includes patterns of mixed parity.

The 19:18 UTC scheduled continuation on December 7 reported a dense construction for even defects and a vanishing adaptive deletion bound. Its two private scratch files have not been recovered in the main workspace. The argument below independently establishes the core construction and strengthens it to whole patterns of arbitrary parity with a sharp feasibility condition. The companion checks are independent of that scheduled run.

For necessity, a native gap a−b cannot equal u₁+u₂−u₃−u₄ with four distinct sites of an ordinary B₃ set: the equality of triples {u₁,u₂,b}={u₃,u₄,a} is impossible regardless of overlap of a,b with the four sites. Any two positions of a copy supply such a four-site difference.

## Selecting the pair totals

Translate S to have minimum zero, and take p large compared with max(F∪{0}) and max S. Seek h∈F_p such that every (h+s)/2 for s∈S is a nonzero square. There are p/2^|S|+O_S(sqrt(p)) such h. Indeed expand the product of (1+χ((h+s)/2))/2, adjusting at most |S| zero positions. Every nonempty product has distinct linear roots and the usual multiplicative Weil bound applies. For a statement of this bound see *Sumsets in the set of squares*, https://academic.oup.com/qjmath/article/75/4/1243/7749340 .

Select h greedily from this set. After h' has been used exclude h−h' in S−S+({0}∪Δ⁺F∪−Δ⁺F) modulo p. Each choice forbids at most |S|²(1+2|Δ⁺F|) candidates, including itself. Within a copy the condition holds modulo p as well for sufficiently large p by the hypothesis. Thus the number chosen is at least p/[2^(|S|+1)|S|²(1+2|Δ⁺F|)]. Across all copies the residues h+s are distinct and their pairwise nonzero differences avoid old native gaps modulo p. Use 0≤h<p henceforth.

## Integer lifting with all carries controlled

Set B=64p, L=65536p³. For every 1≤t≤(p−1)/2 keep a site

    L+B² cent_p(t)+B cent_p(t³)+y,      y=(t² mod p)∈[1,p−1],

where cent_p takes the representative between −(p−1)/2 and (p−1)/2. Each required (h+s)/2 equals exactly one such square y modulo p. Append the site for parameter −t, with the negatives of both signed upper coordinates of t and low coordinate 4p+h+s−y. This low coordinate is positive, less than 6p, and congruent to y modulo p. Consequently the two ordinary sites sum to 2L+4p+h+s, including when the s have different parities. Distinct requested payload residues give distinct antipodal pairs. The bounded digits give the stated uniform physical interval.

In an equality of two triple sums, the number of new sites is equal on both sides because L dominates six maximum digit widths and the old height. Given equal counts, reduce first modulo B. The absolute difference of the low-digit totals plus the old-site totals is <B, so it is zero. The middle-digit disagreement is also <B in absolute value, so the middle and high sums separately agree. With three new sites, reduction modulo p gives equal first, second and third power sums of the field parameters. Newton's identities recover their multiset. With just one new site the first moment recovers it and old pair sums are unique. With zero new sites use F.

With two new sites, equal first and third power sums determine their unordered pair when their common field sum is nonzero, by t³+u³=(t+u)³−3tu(t+u). At zero field sum the pair must be a selected antipodal pair. Its ordinary low-digit total is 4p+h+s. A difference of two distinct such totals cannot be an old native gap, by our selection. Equal low totals mean the same chosen pair. This proves the genuine ordinary B₃ property.

## Infinite consequence and adaptive thinning

Starting from any finite B₃ seed, repeatedly visit every finite normalized integer pattern, with every pattern visited infinitely often. Install a pattern whenever its positive differences avoid the current native gaps. Ensure that the primes increase so rapidly that the old number of sites is o(p) and the new physical block is beyond the old endpoint. Singleton patterns can always be installed. The increasing union A is B₃, its normalized upper density along block endpoints is bounded below by an absolute constant, and its lower density is zero immediately before arbitrarily distant subsequent blocks. Every finite S avoiding Δ⁺A appears at infinitely many stages. In particular

    ℕ_{>0} ∖ Δ⁺A = {positive u₁+u₂−u₃−u₄ with four pairwise distinct sites of A}.

For any prescribed ε(n)→0, the prime at each eligible stage can be taken so large that ε(n)<η_(F,S)/2 for all n≥(p−1)/2. Since |E|≤p, deleting at most ε(|E|)|E| sites cannot hit all the disjoint copies. This is simultaneous robustness for each entire installed pattern.

On the other hand the ordinary payload set W={4p+h+s} satisfies |W+F|=|W||F|≤4p: a repeated sum would give a forbidden shared difference, and W+F lies in an interval with fewer than 4p integers. Removing the negative partner of every selected pair therefore costs at most 4p/|F| sites for nonempty F. In the remaining positive-parameter core, (t,t³) is Sidon by the nonzero-sum calculation (no pair of allowed positive parameters sums to zero modulo p). Distinct pair sums have distinct upper integer codes, while the low totals span at most 2(p−1). Their ordinary separation is therefore at least B−2(p−1)>60p. This adaptive deletion clears all the short four-site defects in the block. The upper-density construction remains lacunary; the positive-lower-density case of the original question remains open.
