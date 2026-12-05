# Only finitely many repunit lengths remain for each fixed step

Let s≥1, k≥2 and d=1+2ˢ+⋯+2^((k−1)s). For every fixed s there are only finitely many k for which d can give a four-uniform permutation in infinitely many even dimensions. The finite candidate set can be explicitly calculated by Pell equations. In particular, for **every even s having no prime divisor larger than thirteen**, all eligible lengths k≥3 are excluded once

    2^(n/2) ≥ 2(d−3)²(d−5)+9.

Length two is the Gold power. The statement allows both s and k to be arbitrarily large, with the displayed cutoff evaluated at the actual exponent. Integers d divisible by three cannot be units in even dimension.

## A prime dividing k−1 gives a ramified specialization

Let p be an odd prime dividing k−1 and prime to s. Modulo 2ᵖ−1, every complete p-term block in the sum visits each binary position once. It follows that d≡1 modulo 2ᵖ−1. On GF(2ᵖ) the derivative (x+1)ᵈ+xᵈ equals one at every input, including zero and one. Hence its folded polynomial P_d(z), with z=x²+x, has at least 2^(p−1) distinct rational preimages of one over this field.

Ramification at one is allowed here. In the Galois closure of a separable cover, inertia orbits on the geometric generic sheets correspond to distinct geometric points of the original smooth cover over that value. A lift of the local Frobenius permutes those orbits. Averaging its fixed-sheet count over the inertia coset gives the number of setwise fixed inertia orbits: a stable orbit contributes one by the stabilizer count, and every other orbit contributes zero. In the present polynomial cover each of the 2^(p−1) distinct rational preimages contributes one. Some arithmetic element above the degree-p Frobenius therefore fixes at least three distinct generic tags. Their ordered triple is in a geometric orbit stable under the p-th Frobenius.

The splitting constant degree divides ord_d(2), which divides sk. Since p|k−1 and p∤s, p is coprime to this constant degree. Thus the triple orbit is stable under the first Frobenius. The [half-field lift and complete-intersection bound](SINGLETON-FIBRES.md) give six original inputs over every even n above the displayed cutoff. The specializations at primes p≥5 dividing k+1, p∤s, were established independently in the [cubic-character argument](REPUNIT-DENSITY.md).

## The remaining lengths

Let S consist of the distinct prime divisors of 6s. A remaining k must have both k−1 and k+1 supported on S. Consequently X=−(k−1)/2 and Y=(k+1)/2 are rational S-units satisfying X+Y=1. The S-unit theorem makes this a finite set. [Beukers and Schlickewei, Theorem 1.1](https://webspace.science.uu.nl/~beuke106/s-units.pdf)

One may compute a complete finite superset without solving a general S-unit equation. Write k²−1=D y² with D squarefree. Then D>1 is a product of distinct primes from S, and y is supported on S. All positive solutions of the Pell equation x²−Dy²=1 arise by taking positive integral powers of its fundamental solution u+v√D. The accompanying code finds that fundamental solution by the regular continued fraction of √D.

Put α=u+v√D and β=u−v√D. These define a Lucas sequence because αβ=1, α+β=2u is an integer, and α/β is not a root of unity. At power j the second coordinate is y_j=v U_j with U_j=(α^j−β^j)/(α−β). If j>30 the theorem of Bilu, Hanrot and Voutier supplies a primitive prime divisor ℓ of U_j. It avoids (α−β)²=4Dv², and the ratio α/β modulo ℓ has exact multiplicative order j by primitivity. Frobenius either fixes or interchanges α and β at this prime. Hence j divides ℓ−1 or ℓ+1. If y_j has only primes from S, then ℓ∈S and j≤max(S)+1. It suffices to inspect j≤max(30,max(S)+1) for each squarefree D, including the full small-index range. [Bilu, Hanrot and Voutier, Existence of primitive divisors of Lucas and Lehmer numbers](https://doi.org/10.1515/crll.2001.080)

## Every even seven-smooth step

Take S={2,3,5,7}. The Pell computation leaves these 23 eligible lengths greater than two:

    4, 5, 7, 8, 11, 13, 17, 19, 26, 29, 31, 41, 49, 55, 71, 97, 127, 161, 244, 251, 449, 4801, 8749.

For each length one of the half-field tests p=11 or p=13 supplies a nonbinary singleton output for every even step residue s mod 2p with p∤s. The selected prime never divides k(k−1). The [complete underlying field table](repunit.csv) and [quadratic-field verifier](verify.py) check the derivative directly for all these residues. Every seven-smooth step automatically avoids the selected prime. The attached records give the Pell discriminant and index of each remaining length as well as the prime used. This verifies the smaller seven-smooth case using only the earlier field table.

    python3 verify-smooth-lengths.py 2 3 5 7


## Every even thirteen-smooth step

With S={2,3,5,7,11,13}, the Pell calculation leaves exactly 67 eligible lengths greater than two, from 4 through 246401. The [Pell certificate](pell-thirteen.json) contains the complete enumeration, including the squarefree discriminant and the power of the fundamental unit. For these 67 lengths select p from {17,19,29} as recorded in [the prime selection](selection.json). The selected p never divides k. It cannot divide s because s is thirteen-smooth.

For each of the p−1 even residue classes of s modulo 2p, the certificate gives three disjoint pairs with a common derivative value. Work in the field K=GF(2^p) represented by the binary modulus in the row. Let ω²+ω+1=0 in its quadratic extension. Each input x=a+bω, b in {0,1}, satisfies x²+x in K. Thus the three pairs give three distinct rational folded tags. At the common output the inertia-coset argument above carries them to three generic sheets even when the value is ramified. Since p is coprime to sk the resulting triple orbit descends. This proves the displayed bound for each remaining length and each allowed step.

The reduced exponent in these tests depends on s modulo 2p and k modulo 3p. Indeed, a block of p consecutive terms of the exponent sum visits every even binary position once modulo 2^(2p)−1. It contributes (2^(2p)−1)/3, so three blocks contribute zero. The replay checks the exponent independently by modular geometric summation at the actual lengths. It repeats the continued-fraction enumeration and evaluates both sides of every original derivative at each of six distinct inputs in the quadratic field using polynomial-basis arithmetic. The generator uses a separate carryless multiplication implementation.

The 572 rows comprise 400 over degree 17, 144 over degree 19 and 28 over degree 29. Repeated lengths with identical residues share a row. The degree-29 table covers k=485. A recorded input integer c denotes x=floor(c/2)+(c mod 2)ω. Its partner is x+1. CSV columns are p, low polynomial, s mod 2p, k mod 3p, reduced exponent, output, and the three integer codes.

    python3 replay-triples.py ../fixed-cores-finite/verify.py

This is an ordinary uniform exclusion with checkable certificates. The registered OEIS A401119 conjecture also ranges over exponents with other binary supports and over dimensions below this bound.
