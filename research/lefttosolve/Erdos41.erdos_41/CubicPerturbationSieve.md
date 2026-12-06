# Cubic approximation with perturbations and multiple witnesses

Let A be any ordinary B₃ set of integers. At every N, for arbitrary real α,β and radius R≥0, consider an injective matching between roots n∈[1,N] and distinct sites a∈A with
```
|a−α n³−β| ≤ R.
```
The matching has size
```
O( (1+R)^(1/9) N exp(−c sqrt(log N)/log log N) )
```
with absolute constants. Both α and β may depend on A and N. Thus a B₃ enumeration cannot agree to bounded error, or even to error exp(o(sqrt(log N)/log log N)), with a single moving cubic on a positive fraction of these ranks. A union of exp(o(sqrt(log N)/log log N)) such charts, each with such a radius and injective assignments in that chart, still captures o(N) ranks. The normalization of the true row may oscillate arbitrarily.

The external input is Croot–Mao–Pohoata–Sheffer–Yip, “A combinatorial large sieve for Sidon sets, distances, and norm forms”, arXiv:2606.17487v2, Theorem 1.7, https://arxiv.org/html/2606.17487v2#S1.T7 . They prove that a B₃[g] subset of the first N perfect cubes has size O(g^(1/9)N exp(−c sqrt(log N)/log log N)). Their R_(A,3) counts nondecreasing triples including repetitions. The transfer here uses their theorem as stated and does not reprove the weighted large sieve or its elliptic-curve input.

## Exact fiber transfer

More generally take pairwise disjoint assigned sets A_n⊂A indexed by 1≤n≤N. They need not have equal size. Let C_k be the set of possible integer outputs a+b+c with a∈A_i, b∈A_j, c∈A_l and i³+j³+l³=k. Suppose |C_k|≤K for every k. If A is B₃[g₀], then for every m≥1,
```
#{n: |A_n|≥m} ≪ N exp(−c sqrt(log N)/log log N) (g₀K)^(1/9) m^(−1/3).
```
Indeed take a nondecreasing triple of heavy root indices with fixed cube sum k. Even if some indices coincide, at least m³/6 different unordered A triples realize this root triple: the m³ ordered choices have at most six permutations in one orbit. Disjoint fibers ensure that distinct unordered root triples give disjoint families of unordered A triples. The total number realized for a fixed k is at most g₀K. Hence the heavy cube indices form a B₃[g] row with g≤floor(6g₀K/m³). Apply the quoted theorem. At m=1 select one element per nonempty fiber to improve the elementary multiplicity bound to g≤g₀K.

The same counting with three copies of a single n shows m≤(6g₀K)^(1/3) for every nonempty layer. Summing the estimate over all m gives the additive-noise occupancy bound
```
Σ_n |A_n| ≪ (g₀K)^(1/3) N exp(−c sqrt(log N)/log log N).
```
The exponent 1/3 on K incorporates the possibility of many assigned sites per root. Counting occupied tubes alone and multiplying by the largest possible local B₃ count would yield a weaker dependence on K.

For real α,β and a common error set E⊂R, assign any individual A-site to at most one root n for which a−α n³−β∈E. The relevant K is at most
```
sup_k | Z ∩ (αk+3β+E+E+E) |.
```
For E=[−R,R] this gives K≤floor(6R)+1. Overlapping tubes pose no difficulty since a site in their union can be assigned to one root. With a singleton assignment per root the stronger 1/9 noise exponent applies, yielding the opening matching statement. With unrestricted assignments one gets the 1/3 bound on all distinct covered A sites. A scattered error set with huge diameter can instead be controlled by the maximum lattice section of its triple sumset, regardless of that diameter.

In particular, if a fixed proportion ηN of roots admit matched sites of an ordinary B₃ set, then on some sum-of-three-cubes fiber the possible offsets have at least a constant times η⁹ exp(9c sqrt(log N)/log log N) integer-spaced values. For a radius-R interval this forces the same lower order on 1+R. Unrestricted cubic growth conditions do not themselves put ranks within such narrow moving tubes.