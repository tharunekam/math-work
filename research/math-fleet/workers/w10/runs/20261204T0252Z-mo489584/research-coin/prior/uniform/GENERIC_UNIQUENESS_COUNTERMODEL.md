# A globally bounded basis with generic unique top rank and the two gap hypotheses

This note concerns a weakening of UniqueSSR to upper-Banach-almost-everywhere uniqueness. It is not a counterexample to the registered theorem.

**Source.** P. Erdős and M. B. Nathanson, *Minimal Asymptotic Bases for the Natural Numbers*, Journal of Number Theory 12 (1980), 154–159, Theorem 2. Original paper: https://www.theoryofnumbers.com/melnathanson/pdfs/nath1980-42.pdf. The theorem constructs a nonnegative order-h basis with multiple exact-h representations on O(x^(1−1/h+ε)) integers up to x. The uniform interval estimate, ratio check and explicit failed UniqueSSR total below are deductions from the displayed construction.

Fix H≥2. For 0≤i<H let A_i consist of all finite sums

    sum_{k≥1} c_k (k+1)^i (k!)^H,     0≤c_k≤k.

Put S=(union_i A_i) minus {0}. Every positive n is a sum of at most H positive denominations: write n in blocks of radices (k+1)^H at place (k!)^H and then expand each block into its H base-(k+1) digits. This gives the unique colored representation with one term from each A_i, allowing zeros. These are consequences of mixed-radix expansion, as in the cited theorem.

**Uniform generic uniqueness.** If an exact H-term representation over A=union A_i differs as an unordered multiset from the colored one, then some family A_i occurs twice after assigning a family to each term. Indeed, one assigned term from each family forces the unique colored representation. Thus the set of totals with two or more exact H-term representations is contained in a finite union of sets of the form

    2A_i + A_{i_1} + ... + A_{i_(H−2)}.

For D_K=((K+1)!)^H, high factorial blocks vanish mod D_K. Each A_i has at most (K+1)! possible residues and 2A_i at most product_{k=1}^K (2k+1), by the possible sums of two digits in block k. Hence, mod D_K, each exceptional pattern occupies a fraction at most

    product_{k=1}^K (2k+1)/(k+1)^2 ≤ 2^K/(K+1)!.

Likewise, the union of supports of positive representations of length <H occupies a fraction at most C_H/(K+1)! of those residues: it is contained in a fixed finite union of sums of H−1 of the A_i, using zero where needed. For each K the upper Banach density of a subset of those residues is at most their periodic density. Sending K to infinity gives zero upper Banach density for both exceptional sets. Consequently f(n)=H and the shortest H-term multiset is unique off a set of upper Banach density zero. In particular there are arbitrarily long intervals of consecutive such totals arbitrarily far out.

**Growth and gaps.** Let a∈S have highest nonzero factorial block k in family i, and write a=c u+t, u=(k+1)^i(k!)^H, 1≤c≤k, 0≤t<(k!)^H≤u. When c<k the next pure leading digit (c+1)u is a denomination. When c=k the number (k+1)u is a pure denomination in family i+1 if i<H−1, and in family 0 at block k+1 if i=H−1. In all cases this gives a larger denomination ≤2a. Also S itself has upper Banach density zero by the same residue count (H≥2), and therefore has unbounded denomination gaps. The integer 1 belongs to S.

**Failure at an explicit positive total.** Put U=2^H. The coins U, U+1, 2U, 2U+1 all belong to A_0. They give two genuinely different two-term representations of 3U+1. This total is not a coin: its second factorial block has digit 3, attainable only in family i=1 with leading coefficient 1, whereas its first block has digit 1, attainable only in family i=0. Neither a still higher block nor a single other family can produce those digits. Hence these two representations are shortest. The set also has infinitely many repeated differences 1 by taking a distant A_0 digit block with or without the first block.

Thus the upper Banach predominance of unique top-rank totals, bounded rank for every integer, the upper ratio bound, and the original unbounded-gap hypothesis can hold simultaneously. Uniformly bounded positive-difference multiplicities and uniqueness on the lower-rank exceptional set are substantive extra restrictions in any remaining proof.
