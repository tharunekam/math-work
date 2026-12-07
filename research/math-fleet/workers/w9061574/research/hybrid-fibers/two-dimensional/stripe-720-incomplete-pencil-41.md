# Three missing directions over the 41-coordinate plane

A single multiplier CRT refinement supplies a proper divisor of `1 + m·2^k·3^l` for every `k = 9 + 7,207,200 u`, `l = 1 + 7,207,200 v`. The 91 supplier primes are fresh relative to the 166,289 stage-16 rows. Their ordinary periods divide 7,207,200. In their common 41-coordinate plane the normal directions 0, 5 and 23 have no supplier. The certificate works on all lifts in those three directions as well.

Use the line through the origin for each of the other 39 directions. This covers every point except the 40 nonzero points on each of the three missing rays. The other 52 supplied affine lines cover all 120 exceptions. For a missing direction s the target point is (−st,t) with t≠0. A repair line k+d·l=c contributes t=c/(d−s), or t=c for the vertical normal l=c. The JSON lists the chosen intercepts; all 1,681 points are checked independently. The maximum concurrence is 39, attained only at the center. Every center therefore misses at least 52 active lines.

For supplier p of joint order 41h the low multiplier phase is fixed by 2^9·3, and its high phase is fixed by its line. The CRT combines the 91 phases using a 495-digit modulus. With the stage-16 power degree divided by 41, all 91 multiplier phases are powers of that degree and have explicit CRT roots. The previous stage-16 roots remain compatible. `IncompletePencil41.cell` and `IncompletePencil41.nonprime` encode the complete infinite cell for the given positive linear multiplier progression.

## Exact limitation of this arrangement

Each of the 91 lines has a private high point. The JSON gives a witness for every line. A low fiber has full high coverage by these 91 fixed rows if and only if every one of its 91 low phases is active. Indeed, missing a single low condition leaves its private high point uncovered. The coprimality of 41 and 7,207,200 lets CRT realize this point at that low fiber.

For a row with generator g of the joint order, let g^a=2 and g^b=3 mod p. Its low condition on the difference from (9,1) is a·s + b·t = 0 mod h. Intersecting these 91 lattices gives precisely 7,207,200 Z × 7,207,200 Z, of index 51,943,731,840,000. Consequently the (9,1) residue class is the only completely covered low fiber for this particular set of 91 phases. This characterization concerns the 91 supplied divisors. An uncovered point can still have another divisor.

The Hermite normal form calculation maintains columns (A,0) and (B,C), initially (1,0),(0,1). For a new equation write U=aA, V=aB+bC, G=gcd(h,U), w=G/gcd(G,V) and z=h/G. The new form has A'=Az, C'=Cw, and B' congruent to A s + Bw modulo A', where s = −(Vw/G)(U/G)^−1 modulo z. For z=1 set s=0. This gives both inclusion directions by solving the congruence for the two old column coefficients.

```bash
python3 stripe_720_power_centers_export.py /tmp/w74-7735.json
node stripe_720_incomplete_pencil_41.mjs /tmp/w74-7735.json
```

This is worker research for the open two-dimensional root. The certificate, the private witnesses and both lattice statements are replayed by the Node checker. The Lean sources assert the positive infinite cell and arbitrary multiplier lifts.
