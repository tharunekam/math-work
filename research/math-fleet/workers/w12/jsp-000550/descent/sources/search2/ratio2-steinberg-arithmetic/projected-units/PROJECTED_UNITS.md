# All nineteen projected S-unit directions for the coefficient-two field

Let F be the degree-36 compositum of the natural and outer sextic fields, let S contain all places above 2, 3, 5, 509, and let e be the integral 2-adic Steinberg projector of the retained coefficient-two descent. The 589 integral elements listed here give **nineteen independent projected S-unit squareclasses**. The earlier representation-theoretic rank calculation gives dimension nineteen for the entire projected S-unit subspace. These classes generate it. Their elliptic local images and the projected 2-primary S-class group are separate questions.

## Integer divisor calculation

Index the 589 elements by j and let A have entries v_P(a_j) over prime ideals P outside S. Every element is integral. PARI recomputes its exact positive norm from its 36 maximal-order coordinates, removes the four S-primes, verifies each supplied prime factor and checks that the list exhausts the norm. For each remaining rational prime it decomposes p in the maximal order, computes every nonzero local valuation and checks its residue-degree-weighted sum against the norm exponent. Across all elements this yields 571 prime ideals above 306 rational primes.

The two rows corresponding to prime number 18 above 4679 and prime number 1 above 4877 agree over the integers. All other rows give distinct rational directions. Hence the rational rank is at most 570. Exact binary elimination gives rank 570, proving equality in both characteristics. The coefficient kernel modulo two therefore has dimension nineteen.

Write L for the integer lattice spanned by the columns of A. Equality of the rational and binary ranks means that none of the nonzero Smith invariant factors is even. In particular, the finite group formed by the saturation of L modulo L has odd order. For a parity relation x take its zero-one lift to the integers. Since Ax is even, Ax/2 belongs to the saturation of L and twice its class modulo L vanishes. Hence Ay=Ax/2 for some integer vector y. The element

$$
       u=\prod_j a_j^{x_j-2y_j}
$$

has valuation zero at every prime outside S. Negative exponents are permitted. Its squareclass is represented by the finite product over those j for which x_j is one. This proves actual S-unit squareclass membership for every coefficient vector in this kernel.

The same matrix shows that 569 individual prime ideals in this list have odd order in the ordinary S-class group. The remaining two have a product of odd order. Indeed the rational column span is precisely the hyperplane equating the two duplicate coordinates. The integer image has odd index in the integral points on that hyperplane. An odd multiple of each of its standard coordinate directions, and of the sum of the two duplicate coordinate directions, is therefore an outside-S principal divisor. This statement concerns only the displayed prime ideals.

## Independent residues and scope

The parent packet provides all 36 reduction maps at each of 22717 and 25873 in the consistently labelled natural/outer embeddings. All 589 elements are units at both primes. The standard-library verifier computes their Legendre bits, applies the sum of the 144 five-cycle actions, and takes products through each of nineteen kernel relations. The resulting 72-bit vectors have rank nineteen. A global square has zero in each residue test. Thus the nineteen projected classes are independent.

The multiplicative projectors preserve S-units. The prior S-unit representation calculation splits the projected rank as eight at infinity, zero at 2, eight at 3, one at 5 and two at 509. The trivial torsion contributes zero. In combination with the independence check, this identifies the *full* nineteen-dimensional component of S-units modulo squares. The possible additional global squareclasses in the projected S-class group have not been counted here.

## Exact replay and algebraic inputs

Run `gp -fq -s 145M valuations.gp` from this directory and compare with `divisor_rows.jsonl`. Then run `python verify_units.py` and compare with `units.json`. Its hexadecimal masks encode the selected factors, with the least significant bit corresponding to element zero. Each following pair consists of the two projected 36-bit residue vectors at 22717 and 25873. The local coordinates of every factor are fixed by `principals.jsonl`. The optional indexing data record the discovery batch and original zero-based row. The proof depends on the exact factors themselves, regardless of how candidate lattices were selected.
