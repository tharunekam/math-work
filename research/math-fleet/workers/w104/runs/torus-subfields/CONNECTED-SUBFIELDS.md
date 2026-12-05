# Propagation of inverse restrictions and a bound on complementary binary weight

The following argument uses complete finite classifications as inputs. It puts restrictions on **every** four-uniform unit exponent at the indicated ambient degrees. There is no inverse-base assumption. In degree 96, for instance, every possible noninverse four-uniform exponent has Hamming weight between 47 and 78. In every multiple of 10,080, only one in 33,046,506,009,940,721,853,568,096,369,938,438,275,601,530,880,000,000,000 unit exponents satisfies the simultaneous restrictions in degrees 28, 32, 36, 40, 42, 48 and 60.

## How a forced inverse restriction propagates

For a degree $k$ with a complete classical classification, the direct noninverse candidates are Gold, Kasami or Bracken–Leander powers. The list may also contain their compositional inverses. Let $g\mid k$ with $g\ge 6$. None of these noninverse candidates restricts to an inverse rotation on $\mathrm{GF}(2^g)$.

Indeed every inverse rotation modulo $2^g-1$ has $g-1$ binary ones. A Gold exponent has at most two after reduction, and a Bracken–Leander exponent at most three. Folding positions modulo $g$ and carrying repeated powers of two cyclically can only reduce their number. For a Kasami exponent put $K(j)=2^{2j}-2^j+1$. Since $K(-j)=2^{-2j} K(j)$ modulo $2^g-1$, a rotation reduces to $0\le j\le\lfloor g/2\rfloor$. Index zero gives one. For positive $j$ the binary expansion has one bit at zero and one in each position from $j$ through $2j-1$. Its weight is at most $1+\lfloor g/2\rfloor<g-1$. Finally the inverse orbit is closed under compositional inversion, so the same exclusion holds for the reciprocal candidates.

Connect two completely classified degrees whenever their greatest common divisor is at least six. Suppose an exponent is four-uniform in an ambient field whose degree is a multiple of every degree under consideration. A restriction equal to the inverse orbit at one vertex forces inversion throughout its connected component. Each edge has a common subfield of degree at least six. On that subfield the inverse restriction at the first endpoint rules out every noninverse class at the next. Each restriction is four-uniform, since it has no more than four derivative inputs per output by inclusion and already attains four on GF(4).

For the seven degrees listed above, degree 48 is inverse-only. It forces 32, 36, 40, 42 and 60. Degree 42 in turn forces 28 on their degree-14 overlap. As in the [common-rotation proof](SIMULTANEOUS-INVERSE.md), all forced rotations have one common index modulo the least common multiple $N=10,080$. If $H$ is the least common multiple of their multiplicative-group orders, there are precisely $N$ allowed residues modulo $H$, and the fraction among all units at every multiple of $N$ is precisely $N/\varphi(H)$. Here

    H = 1229830435634680499295295486667518408663424228943952619508675
    φ(H) / N = 33046506009940721853568096369938438275601530880000000000.

## A gap in the possible binary weights near inversion

Let $D$ be a set of forced inverse degrees, $L=\mathrm{lcm}(D)$, and suppose the graph using just the edges with $\gcd(k,l)\ge h$ is connected. At dimension $L$, any compatible exponent other than the inverse orbit has at least $h+2$ zero bits in its $L$-bit expansion.

Write $d$ as its ordinary positive representative below $2^L-1$ and let $e=(2^L-1)-d$ be its binary complement. A common rotation index $t$ gives $e\equiv2^t\pmod{2^k-1}$ for each $k$ in $D$. Let $w$ be the binary weight of $e$. If $w=1$, $d$ is an inverse rotation. Suppose $2\le w\le h+1$. Reduce the positions of the $w$ unit bits modulo each $k$, merging any pair at an equal position by a carry to the next position, cyclically. Each carry replaces two labeled sets of original inputs by their union. A carry decreases the number of terms by one, so the process terminates. At termination the remaining binary digits represent the nonzero residue $2^t$ and therefore consist of a single digit at $t$ modulo $k$. The all-ones alternative represents zero.

For an original bit at position $a$, its path to this final digit has a length $d_k(a)$ from 1 to $w-1$. Every step advances the position by one. Thus $a+d_k(a)\equiv t\pmod k$. On an edge of the graph the depths at its endpoints agree modulo the gcd. The depths are in an interval of length $w-1\le h$, so they are equal as ordinary integers. Connectivity gives one depth $d(a)$ valid at all vertices. Consequently every original bit position satisfies $a\equiv t-d(a)\pmod L$. The $w$ distinct bit positions now occupy at most $w-1$ residues modulo $L$, a contradiction. This proves the gap. At a larger multiple of $L$ the last pigeonhole argument must be replaced by the actual multiplicities of these residue classes.

| Ambient degree | Inverse restrictions used for the weight bound | Edge threshold $h$ | Minimum number of zero bits of a noninverse candidate |
|---:|---|---:|---:|
| 96 | 32, 48 | 16 | 18 |
| 240 | 48, 60 | 12 | 14 |
| 720 | 36, 48, 60 | 12 | 14 |
| 10,080 | 28, 32, 36, 40, 42, 48, 60 | 6 | 8 |

Projection to an inverse orbit at degree $k$ also requires at least $k-1$ one bits, since the same cyclic carries can only reduce weight. Combining the two bounds yields the stated interval in degree 96.

## Simultaneous density with four further classified fields

At degree 465,585,120 and all its positive multiples, also restrict to degrees 26, 34, 38 and 44. The first three have 25, 33 and 37 complete classical orbits. Their only common condition with the other chosen moduli is reduction modulo three; each Frobenius orbit splits equally between the two unit residues there. Degree 44 overlaps the seven-degree modulus exactly in 15. Its 132 allowed units (three Frobenius orbits) are distributed equally over the four inverse rotations modulo 15, with 33 above each. Hence the total number of allowed residues modulo the joint modulus is

    10080 × 33 × (13 × 25) × (17 × 33) × (19 × 37) = 42635957364000.

Dividing by the exact totient of the joint modulus gives the necessary fraction

    37 / 3744878853794398944302796247649567898233264778655018057173231258321725423616000000000000.

The arithmetic and graph checks run with plain Python. The full-field classification at these large degrees remains open. [Arithmetic verification](check-connected.py) · [Degree 28](../degree28/README.md) · [Degree 32](../degree32/README.md) · [Degree 42](../degree42/README.md) · [Degree 44](../degree44/README.md) · [Degree 60](../degree60/README.md)
