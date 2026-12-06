# Dujella's 666 on the entire signed Pell orbit

On the \((\lambda,h)=(3,1)\) family the two linear lifts add exactly one positive input beyond the constructed marks, namely \(666\) at \(j=4\) on \((1,8,28440881)\). This is the published example of Andrej Dujella. The result here exhausts the two individual lift formulas at every integer \(j\). Other input formulas are outside its scope.

| \(j\) | \(q\) | \(S\) | \(D\) | Third coefficient \(C\) | Plus input | Minus input |
|---:|---:|---:|---:|---:|---:|---:|
| −2 | 8 | 13 | −9 | 161 | 1 | 3 |
| 0 | 4 | 5 | 3 | 17 | 0 | 1 |
| 4 | 2668 | 5333 | 3771 | 28440881 | 666 | — |

At \(j=-2\) both positive inputs already occur among \(1,3,19,120\). The \(j=0\) orbit position has the zero input and the fixed input 1. At \(j=4\) the other positive marks are \(1,609960,3555109,20720703\).

Write \(q=(S+3)/2\), and use \(D^2=2q^2-6q+1\) from EffectiveIndividualLifts.md. For the plus candidate the condition is \(u^2=2q-7=1+8x_+\). Therefore \(2D^2=u^4+8u^2+9\). The integers \(X=2u^2,\ Y=4uD\) satisfy
\[
  Y^2=X^3+16X^2+36X.
\]
Setting \(z=X+5\) gives \(Y^2=z^3+z^2-49z+95\), Cremona 672f3, LMFDB 672.f2. Its integral abscissas are \(-7,-1,2,5,7,23,10663\). At \(z=2u^2+5\) only \(|u|=0,1,3,73\) can occur. Integrality of \(q\) removes zero, leaving \(q=4,8,2668\) and \(x_+=0,1,666\).

For the minus candidate \(v^2=4q-7=1+8x_-\), thus \(8D^2=v^4+2v^2-27\). Here \(X=2v^2,\ Y=8vD\) satisfy \(Y^2=X^3+4X^2-108X\). Taking \(z=X+1\) gives \(Y^2=z^3+z^2-113z+111\), Cremona 1344p2, LMFDB 1344.o3. Its integral abscissas are \(-11,-5,1,10,19,51\). At \(z=2v^2+1\) we obtain \(|v|=0,3,5\); integrality of \(q\) leaves \(q=4,8\) and \(x_-=1,3\).

Starting at \(j=-1,(S,D)=(3,-1)\), the successive steps in either direction are \((3S\pm4D,\ \pm2S+3D)\). The forward step from the start has \(S=5,D=3\); all subsequent forward steps increase \(S\) strictly and preserve positive \(D\). In the backward direction \(D\) stays negative and \(S\) increases strictly. Thus enumerating each direction until \(S>5333\) exhausts the table. The checker verifies every original cubic square, including zero and repeats.

## Enumeration provenance

The coefficient rows, labels and integral abscissas were read at the same immutable ecdata revision, with the source paths and row data recorded in dujella-individual-sources.json. The reviewed LMFDB reliability statement by John Cremona and Andrew Sutherland specifies that the integral points were computed rigorously in two independent implementations, using Magma and SageMath. [Cremona’s data and code](https://github.com/JohnCremona/ecdata/tree/6fedd3ab463a70e52061ebc0b04832ad19fd2e01) · [Reviewed reliability, integral points](https://www.lmfdb.org/knowledge/show/rcs.rigor.ec.q)

For conductor 672 there is a separate enumeration by Rafael von Känel and Benjamin Matschke using their elliptic logarithm sieve for \(S\) the first 20 primes. Their 672f3 row contains 29 points, including exactly 13 with integral coordinates. Removing its eight nonintegral abscissas with denominators \(4,9,25,49,961,1849,197136,442225\) yields precisely the seven abscissas above. The published conductor limit there is 1000. [von Känel and Matschke, data and methods](https://bmatschke.github.io/solving-classical-diophantine-equations/) · [Pinned enumeration](https://github.com/bmatschke/solving-classical-diophantine-equations/blob/97034f286c52b8e64f82bf00816a561aa01e26cd/s-integral-points-on-elliptic-curves-of-bounded-conductor/sIntegralPoints__maxN1000_n20.txt)

Run `node verify-dujella-individual.mjs` to replay the substitutions and the complete signed-index and abscissa filters.
