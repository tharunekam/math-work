# A finite divisor and norm search for nine effective prime factors

Fix five distinct integer columns. Every rational square row whose common reduced root denominator uses at most nine effective prime factors lies in a finite list obtained from the column differences alone. This includes odd denominators with at most nine prime factors and even denominators whose half has at most nine prime factors. Prime exponents and root heights are unrestricted. This construction gives an additional search for the cases escaping the eight-prime four-cycle test.

Write the signed roots as Xᵢ and put Yᵢⱼ=Xᵢ+Xⱼ. Fix one occupied projective sign pattern and switch individual root signs so this pattern becomes zero. There are ten edges of the complete graph on five labels. At each occupied pattern s write χᵢⱼ(s)=sᵢsⱼ with each sᵢ a sign. A nonzero integer edge vector k orthogonal to all the occupied sign rows exists by dimension: there are at most nine rows and ten columns. The all-positive row forces the sum of its coefficients to vanish. Enumerate whenever necessary by repeated edges, separated according to positive and negative coefficients.

For any such k, the reduced numerator m and positive denominator n of ∏Yᵢⱼ^kᵢⱼ divide the positive and negative products of the corresponding column differences, respectively, in absolute value. The proof splits each denominator prime-power between the two opposite edge factors and cancels the powers from the occupied pattern using orthogonality. Both signed roots and negative ratios are allowed. See [the factorization and finite-product theorem](https://github.com/tharunekam/math-work/blob/80f434e04df8d2c4e11ee724a245372fc771980f/lemmas/EdgeMultiplicativeRelation.lean).

For nine distinct occupied patterns there are C(15,8)=6,435 normalized supports. Of these, 5,535 have a missing four-cycle quadrant. Of the remainder, 810 admit a relation with three edge occurrences on either side. The last 90 admit a relation with five on either side and none with three or four. The classification code tests equality of all coordinate sums and requires disjoint support between the positive and negative lists. Two-term relations cannot occur in the 900 remaining supports: for the nine-pattern tables this is also checked directly by the exhaustive relation enumeration.

For a fixed nonzero m/n enumerate offsets as follows. In the multiquadratic extension of Q(t) given by Xᵢ²=t+cᵢ form

    F = n ∏ Y_edge (positive occurrences) − m ∏ Y_edge (negative occurrences).

Eliminate the five radicals in succession. If F=A+XᵢB, replace F by A²−(t+cᵢ)B². The final polynomial is nonzero. Indeed the five linear polynomials t+cᵢ have independent square classes in Q(t), since each has its own simple zero. Thus all independent sign changes of their square roots are field automorphisms. For a nonzero coefficient vector k there is a sign pattern s with Σkᵢⱼχᵢⱼ(s) nonzero: the ten distinct Walsh characters χᵢⱼ are orthogonal on the 16 projective patterns. Near infinity put t=w⁻². A signed edge sum of two roots with the same leading sign has order −1 in w. An edge with opposite signs has order +1 because its two columns differ. On this branch the chosen product therefore has nonzero order and cannot be the nonzero constant m/n. None of the conjugates of F vanishes identically.

The rational roots of that polynomial contain all offsets for the chosen ratio. Test each t+cᵢ as a rational square. With d occurrences per side the norm has degree at most 16d in t, as its 32 factors have root degree at most d and Xᵢ²=t+cᵢ. Large divisor sets can make the complete search expensive even at this small polynomial degree.

The supplied controls manufacture two actual rows with root denominator 3,234,846,615. Their nine local patterns meet every four-cycle quadrant. The first row has a three-against-three relation and the second has only a five-against-five shortest relation. The norm polynomials have degrees 12 and 16, respectively; their squarefree parts have degrees 6 and 8 and both vanish at the constructed offsets. A separate integer fixture for each relation checks extraction of all rational roots. These rows test the method on purpose-built columns. They are distinct from the published catalogue used in the five-by-five search.

    python3 nine_prime_norm.py --output nine-prime-controls.json

The norm implementation uses Python 3 and SymPy. The receipt contains the exact CRT root numerators, columns, offsets, relations, ratios, degrees, and digests of the primitive squarefree polynomial coefficients.
