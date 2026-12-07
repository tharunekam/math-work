# A lower bound for every 8782 representation with a common factor 4391

Use odd coordinates x=2a+1, y=2b+1, z=2c+1 and N=210768=16·3·4391. A common divisor of x,y,z divides N. The odd common gcd can only be 1,3,4391,13173, since 4391 is prime. Suppose g=4391 or 13173 divides all three coordinates. Put X=x/g, Y=y/g, Z=z/g, q=X³+Y³+Z³, and L=X+Y+Z. The integer q is odd. Dividing the original cubic by g gives L=g²q−N/g, so the **signed total** is exactly S=x+y+z=g³q−N.

For both g, this certificate excludes every odd q from −999 through +999 with no bound on X,Y,Z. It follows that |q|≥1001 and |S|≥1001g³−N. More precisely, every original odd coordinate has absolute value at least |S|+2g here. To see this, orient the three signs so T=|S| is positive. Once T≥125, the three pair semisums are −a,−b,T+a+b with a,b>0: their product is (T³−T±N)/24>T³/27, as proved in the height-to-total calculation. They are all divisible by g, so a,b≥g. The three absolute coordinates are T+2a,T+2b,T+2(a+b).

| Common divisor | Absolute signed total is at least | Every absolute odd coordinate is at least |
|---|---:|---:|
| 4391 | 84,747,010,608,703 | 84,747,010,617,485 |
| 13173 | 2,288,169,291,914,949 | 2,288,169,291,941,295 |

## Exhaustion

For a proposed g,q, the program enumerates small residue pairs X,Y and sets Z=L−X−Y, retaining only cases allowing X³+Y³+Z³=q modulo 32,9,5,7,128,27. It enforces odd coordinates at the dyadic moduli. This leaves 141 of 1000 odd q at g=4391 and 50 at g=13173.

The scaled pair semisums U,V,W have sum L and product C=(L³−q)/24, by the identity L³−(X³+Y³+Z³)=3(X+Y)(Y+Z)(Z+X). For each survivor the verifier checks a complete factorization of |C|. All these products are nonzero. At least one |U| is at most the cube root of |C|. Try both signs of every divisor in this range and test the discriminant (L−U)²−4C/U for an integer square with the correct parity. This exhausts every possible signed integer triple without a height cutoff. The 6,508 and 2,128 signed divisor tests return no witnesses. Two synthetic positive controls generated from actual signed odd triples check the full recovery path; the first also discovers a second distinct triple.

Every claimed prime up to 100,000,000 is checked by trial division. For each larger prime p, the input gives a complete recursive factorization of p−1 and Lucas witnesses for its distinct prime factors. The verifier recomputes all modular powers and gcds. Indeed each prime divisor of p must be 1 modulo each prime power in p−1, so it is at least p. The arithmetic consisting of 191 factorizations and these certificates can be verified without a primality oracle, a number-theory library, or a factoring engine.

From the worker directory run `node research/imprimitive-total/verify.mjs`; compare full stdout with `receipt.json`. The cubic substitutions and the signed-total argument concern the indicated common-divisor sectors. Primitive triples and triples of gcd 3 are outside these bounds.
