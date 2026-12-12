# Exact sufficient separation for AP-triple Gram rigidity

This strengthens the preceding generic argument to an explicit arithmetic criterion that can be checked on actual prime coordinates.

Use the complementary diagonal family and assume two actual edges attain the same D. Their local norms are all 1. Write c_ij for the differences of their Gram matrices; |c_ij|<=2. As in ANCHOR-GRAM-ROWS.md, for each row i the equal-distance equation implies

    sum_(j!=i) c_ij/p_j = 0 (mod p_i),

where denominators are inverted modulo p_i, justified by pairwise coprimality. More precisely, multiply this displayed congruence by the product of its denominators to obtain the equivalent integer congruence.

Select one AP triple (p,q,r)=(q-t,q,q+t), with t>0, and let L be the product of all outside primes. Suppose the outside set is nonempty and

    gcd(2t,L)=1,
    p > 6L + 4t sum_(j outside) L/p_j.

The three row congruences, after multiplying by 2tL, tL, 2tL respectively, are

    (2c12+c13)L + 2t sum_(j outside)c1j L/p_j = 0 mod p,
    (-c12+c23)L + t sum_(j outside)c2j L/p_j = 0 mod q,
    (-c13-2c23)L + 2t sum_(j outside)c3j L/p_j = 0 mod r.

Indeed q,r are congruent to t,2t mod p; p,r to -t,t mod q; p,q to -2t,-t mod r. The denominators 2t and t are invertible at the corresponding triple primes because the triple consists of distinct odd primes (e.g. if p divides t then p divides q). The absolute values of all three integer expressions are strictly less than the respective modulus by the stated bound and |c|<=2. Thus each expression is exactly zero. Reduce each integer equality modulo an arbitrary outside prime p_j: only the term c_ij L/p_j survives, times t or 2t; gcd(2t,L)=1 and p_j>=5 imply c_ij=0. All cross-block entries involving the selected triple are therefore recovered from D. The remaining equations force the within-triple difference to have shape (a,-2a,a); the outside-row argument in SYMBOLIC-AP-RIGIDITY.md shows a=0. Hence the entire three Gram rows are recovered even though none is relation-free under the earlier short-congruence definition.

At each fixed pin and label, fix any one recovered row. There are at most two opposite local digit choices (because the local alphabet has two elements), hence at most two nonzero local displacement vectors for this row. For each the recovered projection and norm give at most two global displacement vectors. Thus every actual label has at most four neighbors at every pin, yielding K>=n/4 for arbitrary sparse correlated masks. The condition is on actual integer moduli, not on formal genericity. If the criterion applies successively to each last triple in the prefix list (with the first triple excepted), strip each recovered triple from the norm-difference sum. The first remaining triple then satisfies its AP relation by integer equality; use any outside row from a previously recovered triple to exclude its nonzero internal change. This gives full Gram recovery and K>=n²/8.

The hypothesis is only sufficient; in particular a growing weighted mass does not imply it. We do not assert arbitrarily long chains of prime triples satisfying this explicit condition. The attached finite search tests genuine split-prime AP triples above a seed, using exact primality checks, the displayed inequality, and every complete mixed displacement. It certifies that the selected six-row example has no noncongruent Gram label equality. Unlike the full generic argument, it uses no theorem on prime progressions.

Same-worker ordinary proof and independent arithmetic. This is a restricted obstruction, not a positive root certificate.
