# Explicit transfer of the nineteen S-unit classes to the marked-matching field

Let F be the degree-36 field and M the absolute degree-45 field in the retained coefficient-two descent. Let ξ be the primitive root defining the maximal-order coordinates previously used for F. Over M its polynomial factors into irreducibles of degrees 4, 8, 8 and 16. Write h for the unique degree-16 factor.

For a principal input a in F, write a=A(ξ), with A a rational polynomial of degree below 36. Its image in M is the product of A over the sixteen roots of h. This is the norm from the corresponding degree-16 extension of M, so the product is integral for integral a. The same definition applies multiplicatively to arbitrary representatives of squareclasses.

## Identification of the norm

The 45 embeddings correspond to marked matchings (a pair belonging to a perfect matching). The 36 embeddings correspond to a natural point and an outer pentad. For a fixed marked matching the stabilizer has order 16; its orbits on the 36 embeddings have sizes 4, 8, 8 and 16. Let T send each marked-matching basis vector to the indicator of its unique orbit of size 16. The transpose sends each natural/outer basis vector to a vector of weight 20. Over the binary field the direct enumeration of all 720 permutations checks
$$
   T^t T=e_{45},\qquad TT^t=e_{36},\qquad e_{36}T=T.
$$
Thus the relative norm just defined realizes the isomorphism on projected squareclasses. For each fixed pair the parity sum on the three marked matchings is zero in every column of the transposed map. This recovers the square kernel of the norm from M to the pair field. At a real embedding of M every factor in h is nonreal, since F has no real embedding. All sixteen roots occur in complex-conjugate pairs there. The relative norm of every nonzero input is therefore positive at every real place of M.

## Reconstruction at fully split primes

At each chosen rational prime q, both defining polynomials split into distinct linear factors and both maximal-order power-basis indices are units. The 45 evaluations of h pick out the correct sixteen of the 36 roots separately at each embedding. After multiplying the integral input values, inversion of the evaluation matrix for the maximal-order basis of M gives all 45 integral coordinates modulo q. This is done simultaneously for the 589 input elements.

To obtain a rigorous coordinate bound, take a power of two R for each original basis element for which the monic characteristic polynomial satisfies
$$
 R^d > \sum_{j=1}^d |c_{d-j}| R^{d-j}.
$$
All its conjugates have absolute value below R. Summing these bounds with the absolute coordinates of each input proves a common embedding bound B=21507376. Inverting the rational trace-pairing matrix in M and summing the absolute basis bounds gives D=116 for all elements of the trace-dual basis. For every transferred β its ith coordinate is the trace of β times the corresponding dual element. It is bounded by 45 D B^16. Sixteen completely split primes have product exceeding twice this bound. Centered CRT therefore gives the exact integral coordinates. Two additional primes check them, and the absolute norm identities
$$
 N_{M/\mathbb Q}(\beta)=N_{F/\mathbb Q}(a)^{20}
$$
hold for all 589 elements. The exponent comes from the row weight of T. The common input coordinates and the nineteen product masks in the previous packet now provide explicit factored elements of M representing the full transferred S-unit component.

## Replay

Run `python verify_orbit.py` and compare its output with `orbit.json`. Run `gp -fq -s 255M transfer.gp` and select lines starting with `IMAGE `. Removing that prefix gives `images.jsonl` byte for byte. The lines starting with `BOUND`, `CRT`, `CONTROL` and `ALL ABSOLUTE NORMS` give `reconstruction.txt`. The finite elliptic local tests and the possible additional squareclasses from the S-class group are separate arithmetic calculations.
