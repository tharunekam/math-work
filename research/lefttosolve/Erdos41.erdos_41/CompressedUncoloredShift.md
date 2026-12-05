# Near-quartic diameter for the sharp uncolored fixed-shift construction

There are finite ordinary positive integer B₃ sets of arbitrarily large size t, diameter at most t^(4+o(1)), for which shift 1 is not a single gap and at least (2/3−o(1))t² pairs of triple-sum labels one apart share a vertex. This compresses the free-lattice construction in SharpUncoloredTripleShift.md. It does not produce an infinite cubic-density B₃ set.

## Cluster addresses and three field moments

Use large K, let L=ceil(log K), W=20(L+2), and choose S⊂[0,K] of size K exp(−O(sqrt(log K))) satisfying

    4z=2x+y+w,  x,y,z,w∈S   ⇒   x=y=z=w.

Here is a direct construction along an unbounded sequence of K. Choose integers n→∞, b=ceil(exp(n)), base R=8b, K=R^n. Use numbers with n digits in [0,b−1]. Restrict to the most popular value of the sum of squares of the digits, losing a factor at most n(b−1)²+1. In the given equation no side has a carry. In the digit-vector space z=(2x+y+w)/4. Equality of the squared norms of all four vectors implies equality of all four by strict convexity. The displayed size follows since log K is of order n².

Let M=WK+L and choose a prime 100 max(M+1,(L+2)²)<p<201 max(M+1,(L+2)²), accounting for integer endpoints by Bertrand's theorem. Then p=O(M). For 0≤i≤M set e_i=(i, i² mod p, i³ mod p) with standard integer residue representatives. Use separate integer coordinates h and u. For each z∈S put the following sites, with indices in one contiguous cluster:

    A_i=e_i,                           Wz≤i≤Wz+L
    B_j=−2e_j+(2j−1)h−u,               Wz+1≤j≤Wz+L
    C_i=2(e_i+e_(i+1))−2i h+u,        Wz≤i<Wz+L.

Here e_i has only its three moment coordinates; h and u denote separate unit vectors. The first moment is an ordinary integer, equal to its residue since M<p. Within each cluster the original two families of 2L−1 pair records at shift h persist as exact lattice equalities. There are t=(3L+1)|S| sites, with h not a single gap by class and parity.

## Recovery of triple representations

The u-coordinate and parity of the h-coordinate show equal class counts on the two sides of every equal triple, as in SharpUncoloredTripleShift.md. Within a single class the first three field moments determine any multiset of up to three indices: the A and B classes are scalar multiples of the cubic moment curve, while the C-class moments are triangular polynomials in the index with nonzero diagonal coefficient 4. Newton's identities apply since p>3.

When two classes occur, the h-coordinate gives equality of the class index-sum difference Δ_B−Δ_C, hence Δ_B=Δ_C (left minus right). The ordinary first moment gives Δ_A−2Δ_B+4Δ_C=0. With one class absent this yields zero index-sum difference separately in both occupied classes. The class having just one entry on each side then cancels, and the homogeneous recovery applies.

It remains to compare one entry of each class, indexed by (a,b,c) and (a′,b′,c′). Set k=b−b′=c−c′ and use the first moment to get a−a′=−2k. If k=0 all entries agree. Otherwise k is invertible modulo p. Write ā=(a+a′)/2, b̄=(b+b′)/2, and z̄=(c+c′+1)/2. In the field the B and C moments are −2 times the ordinary moments at b, and four times the moments at z=c+1/2 with second and third coordinates z²+1/4 and z³+3z/4. These formulas for C follow by adding the moments at c and c+1.

Taking the difference in the quadratic coordinate and dividing by −4k gives ā+b̄=2z̄ modulo p. Since the indices are at most M and p>100M, this equality lifts to the rationals. It gives two exact integer convex identities

    4c+2=2a′+b+b′,             4c′+2=2a+b+b′.

Write each index as W times its address plus an integer in [0,L]. In either identity the difference of the two residual parts has absolute value <W. Thus the addresses obey the corresponding equation 4z=2x+y+w, forcing all addresses in it to agree. The two equations share b,b′, so all six indices belong to the same cluster.

In the cubic coordinate, after division by k, the cubic moment difference is

    −6ā²−6b̄²+12z̄²+3−(3/2)k²=0   (mod p).

Substitute 2z̄=ā+b̄, and set d=2(ā−b̄). This yields d²+2k²=4 modulo p. The cluster bounds give |d|≤2L and |k|≤L; since p>100(L+2)² it is an ordinary integer equality. A nonzero k would be ±1 and give d²=2. This completes B₃ recovery including repeated vertices.

## Ordinary integer diameter

Encode the five coordinates with h as the least digit (shift exactly 1), the three moment coefficients at powers D,D²,D³ of D=100p, and u at D⁴. Translate every site by 2D⁴ to obtain positive integers. In the difference of any two three-term sums, absolute values of the first four coefficients are all smaller than D. Successive reduction modulo D therefore reflects equality. It also reflects equality of a single gap to 1. Crucially the residues are assigned to e_i before forming the integer linear combinations which define B and C. This keeps the required local pair relations exact through the final encoding.

The diameter is O(p⁴)=O(M⁴) and t≥M exp(−O(sqrt(log M))). The number of pair records r(1)≥(2L−1)|S| gives S(1)=t r(1)≥[(2L−1)/(3L+1)]t² by the exact classification. The accompanying JS validator checks five concrete clustered integer models through 93 vertices, with arbitrary-precision integer arithmetic. This is a direct construction and combinatorial proof; the full compression is not claimed as a Lean theorem.
