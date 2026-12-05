# A dominant prime factor gives the prime-scale signed peak bound

Let n=pm, where p is prime and p≥n^{.87}. For the exact original generators and the natural logarithm, every global maximizing radius and the median are at most

    (6 log n − log p)/log φ + 24.735 log m + o(log n).

Twice the right-hand side bounds the diameter. In particular, **every** original sequence with p=n^{1−o(1)}, including n=ap for any fixed a, obeys

    every mode and median ≤ (5/log φ+o(1))log n,
    diameter ≤ (10/log φ+o(1))log n.

Uniformly when p≥n^{.87} the mode coefficient is less than 13.89. The cofactor m may itself have arbitrary prime powers.

Since p>√n, CRT gives Gₙ=G_p×G_m. Let A be the original signed ball at

    r=ceil((6 log n−log p)/(2log φ)) + K log log n

for a sufficiently large fixed K. The strict inequality (3−.87/2)/log φ < 5.3374 places r within the established positive-density growth range. Thus |A|≥cφʳ with absolute c>0. Let μ be uniform on A. Every irreducible having a nontrivial p-factor has dimension ≥(p−1)/2, by the unipotent character orbit. For the product of two μ packets their entire squared primitive Fourier contribution, even after inserting any further probability, is at most

    |Gₙ|² / ([(p−1)/2] |A|²) = O((log n)^{−3})

on increasing K. One occurrence is bounded in operator norm and the other by the full Plancherel Hilbert–Schmidt sum. This makes no quasirandomness assumption on G_m.

The remaining nontrivial irreducibles factor through G_m. Append any word law that is sufficiently uniform modulo m and lift its spellings unchanged to Gₙ. If log m≤√(log n), a truly uniform section costs O(log m+1)=o(log n) by the all-modulus diameter theorem. Otherwise use the strong squared Fourier estimate in 4cf19e00ecba1e63f2062c18b3783f13751bdd9a at level m. For any fixed A₀ it gives a law with total nontrivial squared Fourier weight O((log m)^{−A₀}) at radius (24.735+o(1))log m. Choose A₀>6. Then in either case the combined squared Fourier error is O((log n)^{−3}) and so the missing group fraction is at most that quantity.

The resulting radius is the one claimed. The ball exceeds half the group, so its double fills the group. A maximal sphere has fraction at least 1/(Dₙ+1)≫1/log n and therefore cannot occur later. For p=n^{1−o(1)} the cofactor term is sublinear in log n. The argument specializes to the earlier signed-prime concentration, while the CRT conclusion applies to unrestricted cofactors of the indicated size.
