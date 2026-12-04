# Principal relations for the missing degree-36 component

In the coefficient-two length-five descent write $F$ for the degree-36 compositum of the natural and outer sextic fields. The rational primes in $S$ are $2,3,5,509$. Let $e$ be the frozen Steinberg projector, the sum of the actions of the 144 five-cycles modulo two. The global descent requires the 19-dimensional projected $S$-unit part together with control of the projected ordinary $S$-class group. A character unramified everywhere and split above $S$ survives both elliptic local filters. This packet supplies explicit principal relations and two limitations of certification approaches. It does not give the missing class group or an unrestricted elliptic rank.

## Arithmetically nonzero projected relations

The field is the compositum of the reduced sextics $X^6+10X^4-10X^3+4X+10$ and $X^6-2X^5-165X^4+10X^3+1955X^2+732X-7659$. PARI/GP 2.17.2 reconstructs the reduced compositum and its maximal order. The first experiment biased 48 integral lattices towards varying products of primes above $S$, applying distinct logarithmic weights at the 18 complex places. From each lattice it tested 900 short vectors. The floating-point embeddings select candidates only; each accepted norm was recomputed exactly. The file `principals.jsonl` contains all 212 retained integral elements in the maximal-order basis, their full exact norms and complete factorizations of their norms away from $S$.

At a good rational prime splitting completely in the sextic splitting field, the 36 embeddings correspond to one natural root and one outer root. `split.gp` identifies the labels using the pentad invariant. At a unit residue we take all 36 Legendre characters and apply the actual sum of the five-cycle permutation matrices. A place where any coordinate vanishes is discarded for the entire element. The 208 arithmetically mixed elements all give a nonzero projected character; the five split places together give binary rank 80 before imposing support conditions. This finite rank belongs to the measured principal elements in unrestricted squareclasses. It is not the dimension of a Selmer or $S$-unit group.

In 20 cases the norm outside $S$ is a single prime $p$. The element then generates the unique corresponding degree-one prime ideal modulo ideals supported above $S$. These are actual principal class relations in $\operatorname{Cl}_S(F)$. The smallest such prime in this table is $7107026771489$. The mixed element with the smallest largest prime factor in its outside norm has zero-based index 188 and
\[
             N_{S^c}(\alpha_{188})=53\cdot59^2\cdot197\cdot1063\cdot1283.
\]
The exact norm checks, primality checks, and complete factorizations use PARI's `isprime` and maximal-order norm. The checker also proves the four elements with completely $S$-supported norms each have algebraic degree six.

**The initial batch contributes no nonzero projected $S$-squareclass, even by taking products.** For each of the 208 elements, the complete factorizations exhibit a prime $p\notin S$ occurring to exponent one in its norm and absent from the other 211 norms. The splitting field is unramified there. At a chosen prime of the splitting field over $p$, the 36 conjugate valuations of the element are nonnegative, and their sum is one. They are therefore one singleton column. Each singleton column of the actual projector maps to a vector of weight 20. All other 211 elements have zero valuation there. Accordingly the 208 projected classes are independent modulo the space of classes with even valuations outside $S$. The other four elements lie in degree-six subfields and are killed by $e$, since the two degree-six permutation modules have no Steinberg constituent (equivalently use the orbit argument below). One cannot infer information about the size of the full $S$-class group from this obstruction for the sampled span.

## Why normal quadratic towers from the easy subfields miss the component

For $J\trianglelefteq H\le S_6$ with $[H:J]$ a power of two, every odd-order element of $H$ lies in $J$. The character $\chi$ of the Steinberg representation is supported on the identity and elements of orders three and five. Thus
\[
      \dim\chi^J=|J|^{-1}\sum_{j\in J}\chi(j)=[H:J]\dim\chi^H.
\]
In particular an iterated tower of quadratic extensions inside the splitting field above a subfield with zero Steinberg multiplicity still has zero multiplicity. The integral projector belongs to $\mathbb Z_2[S_6]$, so zero rational multiplicity on the permutation lattice means zero after its reduction modulo two. This applies to the ordinary norm-correspondence method from those towers. It makes no assertion about unrelated extensions or about nonnormal subgroups of two-power index.

An independent enumeration of all 65,535 nonzero vectors of the 16-dimensional module gives 127 orbits. There is exactly one orbit of size 36 and one of size 45. The next smallest size is 60, occurring twice. Thus the stabilizer of an individual nonzero character in the module has index at least 36. This specifies the scope of the minimal-degree assertion; it does not rule out a proof using other arithmetic structures.

## A quantitative limit on a small-prime discriminant test

Belabas, Diaz y Diaz and Friedman, *Small generators of the ideal class group*, Theorem 5.1 (equation (16)), give an unconditional sufficient prime-ideal generating criterion with a test function $f$ supported on $[0,\log T]$. Its cosine transform is nonnegative and $f(0)=1$, whence $f(x)\le1$ by positive definiteness. The two archimedean integral corrections involving $1-f(x)$ are nonnegative. A necessary condition for that criterion to succeed is therefore
\[
 \frac4n\sum_{N\mathfrak p^m\le T}\frac{\log N\mathfrak p}{1+N\mathfrak p^m}
       +\gamma+\log(4\pi)+r_1/n\ \ge\ \log|\operatorname{disc}(K)|/n .
\]
At $T=200000$ it fails for both relevant fields, even after setting every available weight to its maximum:

| Field | Maximum-weight upper bound | Lower bound for log root discriminant |
|---|---:|---:|
| Marked-matching field of degree 45 | 5.119 | 5.267 |
| Natural/outer compositum of degree 36 | 5.004 | 5.893 |

The four rational $S$-places alone, even including all powers, give corresponding optimistic upper bounds 4.377 and 3.923. These computations limit the specific unconditional explicit-formula certificate. They do not prove a lower bound on the norms actually needed to generate a class group or rule out more specialized character identities. The primary statement is available on the first author's site. https://www.math.u-bordeaux.fr/~kbelabas/research/OnBach.pdf

For all 17,984 primes through 200,000 the degree-six Frobenius cycle lengths determine both induced splitting types away from $S$. The code constructs those actions on all 720 permutations and checks that results depend only on cycle type. For primes of the index it uses maximal-order prime decomposition. At $S$ it separately factors the actual degree-36 and degree-45 ideals. The standard-library interval computation rounds all upper terms upwards, uses $\pi<22/7$ and verifies $\gamma<H_{1000}-\log(1000)<0.578$. Computing the upper bound over all prime powers with norm equal to the endpoint is conservative.

## Replay

From this directory run `python verify.py`, `python orbits.py` and `python analytic.py` and compare with their JSON receipts. PARI/GP `gp -fq norms.gp` verifies all number-field norms, primality and subfield degrees and should output `[212, 4, 20]`. `gp -fq split.gp` and `gp -fq prime_data.gp` regenerate their corresponding JSONL tables. The optional `discover.gp` recovers the candidate vectors with seed 677509. The norm and relation verifications are independent of that selection process. All output from the degree-36 random-relation BNF discovery is provisional unless the underlying class and unit computations are separately certified.
