# Independent review: two unary seed trees

**PASS for the stated restricted ordinary theorem.** Reviewed source SHA256 `31d93ae92d35b4a5ada4873bb35161ec6f13e17800b72cee5574b34e691abe7f` and manifest `68f23ebd84bc55e5f5a4e0784d0faa89f468d77146541e85a1451a80ca17451b`. I did not contribute to the derivation or edit the author packet. All three packet entries and four pinned inputs match their recorded hashes.

The successful-replay valuation identity supplies squarefree seed roots, multiplicity-one children and disjoint trees; these are not consequences of the weaker H2 inequality alone. With c=1, no core factor remains. A chain with leaf 2^t-1 and height h has total budget h+t and telescoping ratio r/2^(h+t), where r=2^(h+t)-2^(h+1)+1. The formula includes h=0, while the even-a hypothesis excludes that case: a seed prime is 1 modulo4, whereas an odd Mersenne leaf is 3 modulo4.

If neither leaf is3, both ratios exceed3/4, so their product exceeds9/16, contradicting the exact global ratio at most33/64. The leaf3 chain must be5→3: its next putative node9 is composite. The other chain therefore satisfies the exact integer equation 2^(h+1)(2^(t-1)-5)=-4. Since h>=1, divisibility forces h=1 and then t=3, hence the second chain13→7 and a=6. There is no hidden height bound or search.

I independently replayed only the declared witness using trial division and the literal maximum-external-prime transition: numerator states65,70,80,96,128,128,128,128 and active pivots13,7,5,3. Thus orbit3<128 and orbit7=128. Ratios5/8 and13/16 multiply to65/128. The same witness makes B=5 sharp within this restricted class. This tiny check supports attainment; the universal classification rests on the algebraic argument above.

No correction is required. The assumptions remain essential to the scope: c=1, even a>=5, exactly two seed primes, unary trees, and unit nonleaf 2-adic labels. This does not prove unrestricted R47.H3, branching or multi-root cases, or any Lean result. No compilation, broad scan or remote operation was performed.
