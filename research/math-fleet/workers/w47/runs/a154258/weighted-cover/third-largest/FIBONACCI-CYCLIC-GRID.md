# A finite window for paired Fibonacci congruences

On any fixed stride-six block of index pairs, coverage by k chosen odd-prime residues is decided by a square of side 3^k in the progression indices. The square may start at an arbitrary nonnegative pair of offsets. The bound is independent of all prime moduli. The argument works on each admissible stride-six block of the Fibonacci shift problem.

## One-dimensional window

For two residue classes a_i and b_i modulo each positive d_i, let z_i be a complex root of unity of exact order d_i. At an index n the product of (z_i^n-z_i^a_i)(z_i^n-z_i^b_i) vanishes precisely when n is covered. Multiplication expands this into a sum of at most 3^k geometric sequences in n, including repetitions. Applying the difference operator u(n+1)-r u(n) removes the term with frequency r. Induction on the number of terms shows that vanishing at m consecutive indices forces subsequent vanishing for a sum of m such sequences. Periodicity then propagates back to every natural index. Consequently a family having an uncovered index has one in each window of length 3^k.

The threshold is sharp among paired congruence classes. For i from zero to k-1, take residues 3^i and 2·3^i modulo 3^(i+1). Their union is precisely the set of positive indices indivisible by 3^k, including the complete run from 1 through 3^k-1. The next index is uncovered.

## Both Fibonacci coordinate sections have at most two classes per odd prime

Fix an odd prime p different from 5. In the splitting field of X²-X-1 over the field with p elements, the roots α and β are nonzero and distinct, and β=-1/α. For each starting index a use A=α^a/(α-β), B=-β^a/(α-β), and z=(α^6)^j. The Fibonacci recurrence gives

    F_(a+6j) = A z + B/z.

A specified value therefore requires a root of the nonzero quadratic A z²-r z+B. Powers of α^6 repeat modulo their multiplicative order, giving at most two residue classes of j. For the square use y=z² instead. Its value is A²y+2AB+B²/y. The quadratic A²y²+(2AB-r)y+B² has at most two roots. Thus the squared section has at most two residue classes modulo the order of α^12, even in cases where its preimage modulo the unsquared period contains four classes.

At p=5 the double-root formula is F_n=2n·3^n modulo 5, obtained directly by verifying its recurrence and the two initial values. On the same progression F_(a+6j)=2·3^a·(a+j)·(-1)^j. A specified value fixes one j modulo 5 at each parity, hence at most two classes modulo 10. Its square fixes at most two j modulo 5. A section with no solutions can be omitted. A single residue is represented by a repeated pair.

For fixed t, every condition F_(a+6s)+F_(b+6t)²=c_p is a union of at most two residue classes in s. For fixed s the corresponding assertion holds in t using the squared section. Given coverage of the finite square, apply the one-dimensional window first along its rows and then along its columns. Conversely, failure of global coverage implies failure within every square of these dimensions. The sharpness construction above concerns arbitrary paired congruence classes.

## Independent period bound for an essential representative

Suppose a row has a private index for a representative p, so that the k other representatives comprising its peers leave at least one index uncovered. At every length-3^k window those peers leave an index uncovered. If all representatives together cover the row, p must hit every such window. Write a≤b for its two residues modulo d in [0,d). The two respective gaps have lengths b-a-1 and d+a-b-1 when the residues differ. Thus b-a≤3^k and d+a-b≤3^k, giving d≤2·3^k. For coincident residues the second inequality gives d≤3^k. In an irredundant two-dimensional cover a private grid point supplies the requisite row for each distinguished representative. The ternary layers followed by the pair 0,3^k modulo 2·3^k attain the larger bound among abstract paired covers.
