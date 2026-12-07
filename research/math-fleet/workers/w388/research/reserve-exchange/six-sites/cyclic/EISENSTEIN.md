# Six exposed sites with six choices each can resist all reserve reassignments

At cutoff 3709 take the 12,629 integers from 0 through 12,628. Use the 511 fixed rows in `cover-3709.json`, retain donor 7 in class 0, and reserve the primes (131,139,193,229,137,409). These are exactly all 518 primes through the cutoff. Removing the six reserves leaves the six anchors

`(10960,4908,262,1668,7720,12366)`.

Removing the donor too exposes six further sites, in the order

`(9912,3598,0,2716,9030,12628)`.

The fixed rows cover every other site. Each reserve exceeds the square root of the interval length, and the six anchor residues at that prime are distinct. Index both tuples and the primes from zero. For the reserve in position r, exposed site i lies in the class of anchor j exactly when j=i+r mod 6.

Covering the six anchors with six primes therefore requires an anchor permutation j(r). The exposed sites hit are j(r)−r mod 6. Their sum is 0 mod 6, whereas the sum of six distinct residues would be 3 mod 6. Every reassignment misses an exposed site. Exhaustive enumeration of all 720 permutations finds 144 missing one, 324 missing two, 216 missing three, 30 missing four and 6 missing five. Restoring donor 7 covers all the exposed sites, and assigning each reserve to its own anchor completes the original cover. The modular sum is the classical obstruction for even cyclic Latin squares. This realization concerns replacing a donor with specified remaining rows; no maximality of the initial cover is assumed. Run `python3 -I verify.py` for a direct integer replay.

## How to build the six cyclic rows

Write ω²=ω−1 and use the integral basis (1,ω) of the Eisenstein integers. Multiplication by ω sends (x,y) to (−y,x+y). The first coordinates of its six rotations of (x,y) are (x,−y,−x−y,−x,y,x+y). Set α=2+ω, z=A+Bω. Take these first coordinates from αz for S and from α·conjugate(z) for U. Multiplication by α has coordinate rule (a,b)↦(2a−b,a+3b); conjugation sends (A,B) to (A+B,−B).

For r=0 through 5, the coefficient pairs of z−ωʳ·conjugate(z) are, respectively,
```
(−B,2B), (A−B,−(A−B)), (2A,−A),
(2A+B,0), (A+B,A+B), (0,A+2B).
```
Thus divisors of L=(B,A−B,A,2A+B,A+B,A+2B) enforce the six rotations. At the finite point (1930,262), take q_r=L_r/D_r with D=(2,12,10,18,16,6); these are the six primes listed above. Translating every coordinate by 6314 gives the displayed sites. Since A+3B≡0 mod 7 but B is nonzero mod 7, αz vanishes in both components of the split ring modulo 7. Indeed the roots of the defining polynomial for ω are 3 and 5 and α vanishes at 5. The conjugate tuple leaves the six distinct nonzero residues. The explicit finite enumeration also verifies this directly.

## Unbounded prime-cutoff realization

Set M=2·3·5·7·11·lcm(D). Set A=1930+Ms and B=262+Mt for integer s∈[2T,2.01T], t∈[T,1.01T]. Each of L_r/D_r is a positive integral affine form of size comparable to T, and their rational directions are pairwise independent. At primes through 11 the forms reduce to their six constant prime values, all nonzero. At a prime p>11 the six nonconstant linear forms exclude at most six lines, which cannot cover the plane. For all sufficiently large p the forbidden lines have distinct directions, so the normalized local factor is 1+O(p⁻²). The positive singular series and the finite-complexity linear-equations-in-primes theorem give ≫T²/(log T)⁶ parameter pairs with all six quotients prime. The finite-complexity bound is four by putting the other five forms into singleton classes. Prime powers of exponent at least two contribute at most O(T^(3/2)·polylog T) with the von Mangoldt weights. [Green and Tao, *Linear equations in primes*](https://annals.math.princeton.edu/2010/171-3/p08), [Green, Tao and Ziegler, *An inverse theorem for the Gowers norms*](https://annals.math.princeton.edu/wp-content/uploads/annals-v176-n2-p11-p.pdf).

Exclude equalities among the twelve coordinates and among the six primes. Also exclude an equality U_i−U_j=kq_r for i≠j. The bounded parameter box makes k range over a fixed finite set, since all coordinates and q_r have order T. None of the excluded affine equalities holds identically, by the direct finite point. Their union therefore costs O(T) lattice points. After translating all sites to the shortest containing integer interval, its length H has order T and all six reserve primes exceed √H. The six donor sites are congruent mod 7 and none of the anchors is in that class. At p=2,3,5,11 the constant residues coincide with the finite example before translation, so the twelve sites omit a class. At every p≥13 they omit one by cardinality. Translation preserves admissibility at all these primes.

Sieve the interval using one class sparing all twelve sites for each prime p≤H other than the six reserves and the donor. The one-dimensional large sieve gives O(H/log H) survivors already from p≤√H, p≠7. In the reciprocal denominator one may use squarefree integers ≤√H coprime to 7, whose reciprocal sum has order log H. Choose a distinct prime in (H,C H] for each unwanted survivor after the preceding sieve, with the fixed constant C large enough for the prime number theorem. Such a row can hit only one site of the interval, so it spares all twelve. All unused primes through C H may be assigned a missing class. These fixed rows leave precisely the desired twelve sites, completing the same nonextendible system at arbitrarily large cutoff. [Montgomery and Vaughan, *The large sieve*](https://doi.org/10.1112/S0025579300004708).

This proves a necessary limitation on any degree-only rerouting rule for six exposed sites using this prime–anchor model. A universal degree threshold must be at least seven. The sufficiency of seven does not follow from this construction.
