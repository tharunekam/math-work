# An extra mark at the length where prime-power averaging is tight

Let S be a modular Sidon set of b marks in a cyclic group of order M, and let h(L) be the ordinary Sidon maximum in [1,L]. For nonnegative integers r≤L with L+r≤M,

$$
b(L+r)\le M h(L)+r^2.
$$

For each translate of an arc of length L+r, count the marks in its first and last r positions as U and V. Trimming either end leaves an interval of length L, so the number of marks in the whole arc is at most h(L)+min(U,V)≤h(L)+UV. The b marks are counted b(L+r) times in total over the M translates. To sum UV, fix one position in each of the two strips. They are different modulo M because the strips are disjoint. Each ordered nonzero difference appears at most once in S, so at most one translate occupies both positions. The r² ordered choices give the result. This proof includes r=0.

Now let b be a prime power and use the Bose–Chowla set of b residues modulo M=b²−1. For any integer 1≤a≤b−2 put L=(a+1)b−1. Taking r=1 yields b²(a+1)≤(b²−1)h(L)+1. If h(L)≤a+1, the right side would be at most b²(a+1)−a. Thus h(L)≥a+2. When a,b are consecutive prime powers, the previous averaging guarantee at exactly this length was a+1. The proof constructs the additional mark by choosing a translated window. It requires no assertion about the size of actual gaps between prime powers.

For a band of lengths, take s=⌊b/2⌋ and write g=b−a−1. At L=(a+1)b−1−j the same conclusion follows whenever s≤L, L+s≤M and bj<⌊b²/4⌋−g. Indeed s(b−s)=⌊b²/4⌋. These conditions give order b consecutive integer lengths at the upper end of that band for large b. For example, with a=5 and b=7 the bound gives seven marks at lengths 40 and 41, where the preceding averaging argument yielded six.

Optimizing this strip correction gives at most q²/[4(q²−1)] above the unrounded window average for any prime power q. At L=(a+1)b−1 with consecutive prime powers a,b, the previous average from any larger prime power is at most a+1. Its strip-enhanced integer guarantee is therefore at most a+2. The gain is real, while a subpolynomial deficit for the full theorem still requires another idea if the surrounding prime powers have a large gap.
