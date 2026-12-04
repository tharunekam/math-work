# Rare distances for sets covered by complex arithmetic progressions

Identify the Euclidean plane with ℂ. Suppose n≥2 sites P lie in a union of t complex generalized arithmetic progressions, each of rank at most a fixed r, each integer coordinate ranging over an interval of length at most n^C for a fixed C>0. The progressions may have unrelated complex generators and translations and may overlap or be nonproper. Neither coefficient heights nor Euclidean diameters are restricted.

There is a positive function F(n)=exp(O_{r,C}(log n/log log n))=n^o(1), uniform over all these progressions, for which the number of positive lengths on at most n unordered pairs satisfies

    R(P) ≥ floor((n−1)/(t³ F(n)²)).

In particular t=n^o(1) gives R(P)≥n^(1−o(1)). The quantitative bound still gives R(P)≥n^(1−3β−o(1)) when t≤n^β for a fixed β<1/3. The statements involving log log n are asymptotic; enlarging F on bounded n handles small cardinalities.

## Fixed products in bounded-rank complex progressions

Mei-Chu Chang's Proposition 3 and Remark 1 bound the number of distinct complex factorizations of a fixed nonzero scalar into two elements from a bounded-rank complex generalized arithmetic progression. The stronger form actually proved in equation (3.3) allows two different progressions of ranks d,d′ and arbitrary complex translations, with coefficients ranging in [−J,J]. For fixed d,d′ the factorization count is at most exp(O_{d,d′}(log J/log log J)). It counts values of the factors, irrespective of multiple coordinate representations and with no properness requirement. We use it only on nonzero products.

For any such progression H of rank ≤2r and side bounds ≤2n^C, the distinct vectors z∈H of prescribed positive Euclidean length d inject into the factorizations z·conj(z)=d² with the two factors in H and conj(H). Thus at most F(n) vectors occur. This holds with arbitrary translation of H; recentering integer indices and passing to complex conjugates preserve the hypotheses.

For two covering progressions G_i,G_j their difference is a translated progression of rank ≤2r with the asserted side bounds (list both sets of generators, with the second negated). Summing this bound over at most t² ordered pairs shows that the number L of unsigned displacements at any fixed length in P is at most t²F(n). For any center p whatsoever, the number of sites of P at a prescribed positive distance is at most tF(n), by applying the same estimate to each G_i−p. Both bounds are uniform in p and the length.

For a subset of P of diameter d, any unsigned displacement h of length d occurs on at most one unordered pair: two starts x,y with x,x+h,y,y+h in the subset would imply |x−y|²+d²≤d² by the parallelogram identity. Thus there are at most L diameter pairs, covered by at most L sites by selecting one endpoint per pair. Repeatedly delete such a cover. Each positive diameter strictly decreases. At an original center there are at most m=tF(n) neighbors of any selected length, so after k=floor((n−1)/(mL)) deletions of covers, every selected length has at most kLm≤n−1 original edges. Before its last cover at most (k−1)L≤n−2 sites have been deleted when k>0, so k different diameters exist. Using the integer upper bounds for m and L, with F rounded upward, proves the stated inequality.

## Bounded additive doubling

If |P+P|≤K|P| for fixed K, Green and Ruzsa's Theorem 1.1 contains P in a coset progression of rank O_K(1) and size O_K(n). Its finite subgroup is trivial in (ℂ,+), and the arithmetic progression is proper. Its side bounds are therefore O_K(n). Taking t=1 proves

    |P+P|≤Kn  ⇒  R(P)≥n exp(−O_K(log n/log log n)).

An O_K(1) enlargement of the implied constant absorbs floors and the n−1 term for large n. A union of t=n^o(1) sets of uniformly bounded additive doubling also satisfies R(P)≥n^(1−o(1)), even if the individual sets are not translates of each other.

## Adding arbitrary outliers

Suppose q=n−s sites Q satisfy the progression-cover hypotheses, with actual bounds L_Q on unsigned displacements per length and m_Q on circle occupancy centered in Q. The same deletion proof for k=floor((q−1)/(2m_Q L_Q)) successive diameters gives k lengths with Q-multiplicity at most q/2. Adding s arbitrary sites creates fewer than ns new unordered pairs. Each of these k lengths that ceases to be rare at the n-site threshold requires more than n−q/2≥n/2 new pairs. Hence

    R(P) ≥ floor((q−1)/(2m_Q L_Q)) − 2s.

In particular a set differing by at most n^(1−ε) arbitrary additions, for fixed ε>0, from a set covered by n^o(1) progressions as above still has R(P)≥n^(1−o(1)). This last conclusion does not require the added sites to lie in any progression.

Primary sources:

- M.-C. Chang, “Factorization in Generalized Arithmetic Progressions and Application to the Erdős–Szemerédi Sum-Product Problems,” Geometric and Functional Analysis 13 (2003), 720–736, Proposition 3 and Remark 1, proof equation (3.3). [DOI](https://doi.org/10.1007/s00039-003-0428-5), [author manuscript](https://math.ucr.edu/~mcc/paper/110%20Factor.pdf).
- B. Green and I. Z. Ruzsa, “Freiman's theorem in an arbitrary abelian group,” Journal of the London Mathematical Society 75 (2007), 163–175, Theorem 1.1. [DOI](https://doi.org/10.1112/jlms/jdl021), [author manuscript](https://arxiv.org/abs/math/0505198).

These conclusions are ordinary mathematics for the stated families. Chang's factorization theorem, Green–Ruzsa's structural theorem and the full unrestricted Erdős 132 statement are not formalized in this note.
