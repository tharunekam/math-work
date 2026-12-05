# Bounded additive discrepancy for triangular inputs

Let D(m) concatenate the absolute differences between successive decimal digits, and put E(m)=D(m)−⌊m/10⌋. For each fixed C≥0, there are only finitely many positive triangular integers m with |E(m)|≤C. Hence |E(Tₙ)| tends to infinity. This excludes a construction of infinitely many members of A087597 from outputs differing from the leading input digits by a bounded integer.

## Decimal rigidity

Write x>0 for a prefix, b for its last digit and a for the next digit. Appending a gives

    D(10x+a) = 10D(x) + |b−a|,
    E(10x+a) = 10E(x) + |b−a|−b.

At the first digit E=0. The correction lies in [−9,9]. The sign of a nonzero E therefore stays fixed, and after |E| reaches 2 each new digit multiplies |E|−1 by at least 10. For fixed C this leaves a bounded number of digits, including the digit at which the threshold is crossed. The case C<2 allows no such threshold crossing.

While E=0, the next digit obeys |b−a|=b, equivalently a=0 or a=2b. Starting from a positive digit, the nonzero chain has length at most four, and a zero forces all further digits to be zero until the prefix leaves E=0. At E=1, a transition staying at 1 requires |b−a|−b=−9, equivalently b=a=9. At E=−1, remaining at −1 requires |b−a|−b=9, equivalently b=0 and a=9. This last transition can occur at most once before |E| increases. Once a positive state has been reached, no negative state can occur, and conversely.

A single prefix path cannot have both a variable run of zeros at E=0 and a variable run of nines at E=1. Leaving a zero at E=0 gives E=a>0 with last digit a. If a≥2 the tail is already bounded. If a=1 the last digit is 1, so the next step cannot stay at 1. It follows that every allowable word belongs to a finite union of families consisting of a fixed prefix, an arbitrary run of identical zeros or nines, and a fixed suffix, together with finitely many bounded-length words. The suffix after the last repeated digit can have only bounded length by the threshold argument. For either repeated digit, the values in each family have the form A·10ᵏ+B with fixed integers A>0 and B. For a prefix value u and a suffix of length s and value v, use A=u·10ˢ, B=v for a zero run, or A=(u+1)10ˢ, B=v−10ˢ for a nine run. The repeated run can start at the leading digit only for nines, where the same expression holds with u=0. The prefix is nonempty before a zero run.

## Finiteness for triangles

If Tₙ=A·10ᵏ+B, write k=3h+r, 0≤r<3, X=10ʰ and Y=2n+1. With L=8A10ʳ, the equality becomes

    Y² = L X³ + 8B + 1.

Set U=LX and V=LY. Then V²=U³+L²(8B+1). Its constant term is a nonzero integer because L>0 and 8B+1≠0. This nonsingular elliptic curve has only finitely many integral points by Siegel's theorem. Distinct h give distinct U. There are finitely many templates and three choices of r, which proves the claim. The argument uses finiteness of integral points and gives no numerical threshold for general C.

Reference: J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Chapter IX, §3, Siegel's theorem. https://doi.org/10.1007/978-0-387-09494-6

## Exact result at C=0

For positive inputs the equality E(m)=0 forces every prefix discrepancy to be zero, by sign preservation. The sixteen possible nonzero doubling prefixes are 1 through 9, 12, 24, 36, 48, 124, 248, and 1248. Every equality input is m=c·10ᵏ for one of these c, k≥0, and conversely every such word satisfies the equality.

If m=Tₙ, then n(n+1)=2c·10ᵏ. Every prime dividing this product is at most 31. Table A of D. H. Lehmer's *On a problem of Størmer* gives 1,611,308,699 as the largest starting value of a pair of consecutive positive 31-smooth numbers. Thus n≤1,611,308,699. Enumerating the sixteen prefixes times powers of ten only up to this triangular bound gives precisely 1, 3, 6, 10, 36, 120, and 300 as positive triangular inputs. The outputs are respectively 0, 0, 0, 1, 3, 12, and 30. The five inputs with triangular outputs are 1, 3, 6, 10, and 36. If m=0 is included, it contributes D(0)=0. Among positive triangle-to-triangle inputs satisfying the stronger equality 10D(m)=m, only m=10 remains.

Reference: D. H. Lehmer, *Illinois Journal of Mathematics* 8 (1964), Table A, row for qₜ=31. https://doi.org/10.1215/ijm/1256067456

The script check_exact.py reproduces this last finite enumeration using integer square roots. The full infinitude conjecture for A087597 remains open.
