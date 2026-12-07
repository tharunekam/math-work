# Exact weighted optimization of the two-part parity construction for K₅⁴

Take a sign matrix with a row side and a column side. Admit all four-sets split 3+1 across the sides. Admit a 2+2 rectangle exactly when its four signs multiply to −1. A five-set with four on one side contains an absent homogeneous four-set. In a 3+2 split, two of the three rows have the same product on the two columns, giving an absent even rectangle. The same argument covers the transposed split. Thus the construction is K₅⁴-free. This is the Hadamard construction reviewed by Keevash. [Hypergraph Turán problems, p. 26](https://people.maths.ox.ac.uk/keevash/papers/turan-survey.pdf#page=26)

Let a and b be the side masses, with a+b=1, and p and q their internal probability vectors. Write z=ab and

    U = Σᵢ,ⱼ pᵢpⱼ (Σᵥ qᵥ sᵢᵥsⱼᵥ)².

The probability of an odd rectangle in four independent conditional samples is (1−U)/2. Expanding the squared correlation gives the expected product of the four signs. The weighted four-edge density is therefore D=4z−5z²−3z²U, with exact deficit

    11/16 − D = (1/4−z)(11/4−5z) + 3z²U.

The diagonal i=j contributes Σpᵢ², and transposing gives the same inequality with Σqⱼ². If either side has at most m positive weights, then U≥1/m. Since z≤1/4 and 4z−(5+3/m)z² is increasing up to 1/4, we obtain D≤11/16−3/(16m) for all normalized nonnegative weights.

Every m×m Hadamard matrix reaches this finite bound using a=b=1/2 and uniform internal weights. For m=2ᵗ, index rows and columns by F₂ᵗ and set sᵢⱼ=(−1)^(i·j). For i≠j, flipping a bit on which i and j differ pairs terms of opposite sign in their inner product. Thus U=1/m. Taking m→∞ recovers d(5,4)≥11/16 for the registered extremal problem. At finite order the unweighted simple graph has exactly 2m·choose(m,3)+choose(m,2)m²/4 edges for even Hadamard orders. The weighted formula measures densities after taking arbitrarily many independent clones, which accounts for its different finite-order correction.

The mathematical conclusion here is exact for the parity construction with a bounded number of colours. It leaves the unrestricted K₅⁴ extremum open. The Lean module proves the correlation and optimization steps conditional on the sign matrix representation and has a pending kernel check. The native verifier enumerates the full small sign matrices, tests all five-sets, and independently computes weighted probabilities using rational arithmetic.
