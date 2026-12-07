# Sixty-three nonconcurrent affine lines on the high plane at 41

There is a CRT refinement preserving every one of the 166,289 previous multiplier residues on which every exponent pair k=9+59431940568000u, l=1+59431940568000v has a proper divisor of 1+m·2^k·3^l. The 63 new prime rows all have high coordinate 41. No point is incident to more than 22 of their affine lines. In particular every proposed pencil center misses at least 41 active lines. The power degree is the previous centered degree divided by 41, permitting the required nonzero high intercepts. If the previous multiplier was an E-th power, it is automatically an (E/41)-th power with seed replaced by its 41st power, so the extension is compatible with all previous local multiplier residues.

Over F₄₁, put f(0)=0 and f(a)=aχ(a) for nonzero a, where χ is the quadratic character. Let S consist of (f(a)−f(b))/(a−b) for pairs a≠b. The exact table has |S|=22. Use the 41 lines X+aY=f(a) and the 22 lines Y=t for t in S. For Y outside S the map a↦f(a)−aY is injective, hence surjective, so one of the first 41 lines hits every X. For Y in S the corresponding ordinate line suffices. The change of variables X=l, Y=k+3l is invertible and realizes the slope multiplicities of the available primes. Exhaustive counting gives 1,219 points on one line, 60 on two, 400 on three and two points on 22. There is neither a complete parallel class nor a complete pencil. This construction on the high plane is the standard dual form of the graph-and-directions construction for blocking sets.

Each selected prime p has joint order 41h, gcd(41,h)=1, h dividing the displayed low period. Its low phase matches F=2^9·3. For a finite high slope d, normalize 3^h=(2^h)^d mod p; for the infinite direction, 2^h=1 and 3^h has order 41. This determines a unique high component for the requested intercept c by raising the nontrivial generator to c/h modulo 41. Multiply the high and low target components and set m to the negative inverse of their product modulo p. All 63 local multiplier values and their compatible (E/41)-th roots are in the JSON, together with their 323-digit CRT modulus and residues. Taking arbitrarily large representatives ensures proper divisibility. This statement covers the indicated infinite exponent cell; the full root remains open.

```bash
python stripe_720_power_centers_export.py /tmp/w74-7735.json
node stripe_720_redei_41.mjs /tmp/w74-7735.json
```

The checker recomputes the finite-field graph, all 22 determined slopes, prime orders, high offsets, every one of the 1,681 affine incidences, the power roots, CRT congruences and disjointness from the old prime pool.
