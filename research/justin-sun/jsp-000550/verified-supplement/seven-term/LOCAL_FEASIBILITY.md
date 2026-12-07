# Local feasibility and all overlapping equalities for length seven

All 22 admissible defect ratios admit solutions of the product equation in every $\mathbf Z_p$ with equal local LCM valuations. The two finite products at these points are nonzero and the points are smooth over $\mathbf Q_p$. All 1,605 admissible ordered pairs of center residues modulo 60 survive simultaneous tests at arbitrarily high finite prime powers. The real exterior branch also contains points at arbitrarily large centers separated by at least seven. These give a locally soluble problem on every ratio. Nine ratios nevertheless force 11 into the common LCM. Above 7 this is the complete list of locally forced primes.

## Defect classes

Write $x=n+4$, $F(x)=\prod_{i=-3}^3(x-i)$ and $d(x)=F(x)/\operatorname{lcm}(x-3,\ldots,x+3)$ for integral $x\ge4$. At a prime $p$ the valuation of the defect sums, over $p^e$, the number of multiples beyond the first in the block. This gives three independent contributions.

| Prime | Valuation of $d(x)$ |
|---|---|
|2|2 when $x=0\pmod4$, 3 when $x=2\pmod4$, 4 when $x$ is odd|
|3|2 when $x=0\pmod3$, 1 otherwise|
|5|1 when $x=2,3\pmod5$, 0 otherwise|

The values are exactly $12,24,36,48,60,72,120,144,180,240,360,720$. Their multiplicities per period are recorded in `local.json`. The independence of these residue choices follows from CRT. For ordered equal-LCM blocks $aF(y)=bF(x)$ with $b/a=d(y)/d(x)>1$ in lowest terms. Exactly the following ratios occur between defect classes:
\[
6/5,5/4,4/3,3/2,5/3,2,12/5,5/2,3,10/3,15/4,
4,5,6,20/3,15/2,10,12,15,20,30,60 .
\]
The pinned kernel checks the residue formula for every natural start and the exhaustive ratio implication in [SevenLocalDefect.lean](https://github.com/tharunekam/math-work/blob/86982321ee793bf21d9e7c5a8133d9b572545925/research/math-fleet/workers/w12/jsp-000550/descent/sources/c/SevenLocalDefect.lean). The code enumerates defect residue pairs and verifies attainability of every listed ratio between ordered disjoint starts as defect values. Actual equality of their LCMs requires the additional product equation.

## Genuine local solutions to arbitrary precision

Let $i\in\{-3,\ldots,3\}$ and $D_i=F'(i)=(-1)^{3-i}(3+i)!(3-i)!$. Each residue of modulus 4, 3 or 5 contains a possible root $i$ of $F$; $v_p(D_i)$ is exactly the corresponding entry of the table for that root. Fix the two fully specified center residues modulo 60 of any increasing defect pair, and write $b/a$ for their ratio. At each $p=2,3,5$ choose roots $i,j$ congruent to these centers modulo its respective modulus. At every $p\ge7$ choose $i=j=0$. Then $c=bD_i/(aD_j)$ is a $p$-adic unit.

Take any $N\ge4$ and put
\[
 \Phi_i(U)=\frac{F(i+p^N U)}{p^ND_i}
 =U\prod_{k\ne i}\left(1+\frac{p^N}{i-k}U\right).
\]
All these coefficients are integral in $\mathbf Z_p$, and $\Phi_i(U)\equiv U\pmod p$, since the nonzero differences have absolute value at most six. The equation $\Phi_j(U)=c\Phi_i(1)$ has a unique simple lift from $U=c\pmod p$ by Hensel's lemma. Therefore $x=i+p^N$, $y=j+p^NU$ give $aF(y)=bF(x)$ and nonzero products. In each block the unique closest entry to zero has valuation $N$; all other valuations are those of $i-k$ or $j-k$, at most two. Hence both local LCMs have valuation $N$. The derivative at the lifted root is a nonzero multiple of a unit, so the point is smooth over $\mathbf Q_p$.

For any finite collection of places and precisions, CRT yields positive integral representatives of these local coordinates with $y\ge x+7$. Their equations hold to the prescribed precisions. Over the reals $F$ is positive and strictly increasing for $x\ge4$, and the unique $y>x$ with $F(y)=(b/a)F(x)$ satisfies $y/x\to(b/a)^{1/7}>1$. The computations replay eight free Hensel digits for each of the 1,605 ordered residue pairs at $2,3,5$ with a joint CRT representative, and at eight additional primes for all 22 ratios. The analytic lifting proof gives all digits and all primes. More restrictive globally indexed covers may impose additional compatibility conditions.

## Locally forced primes in the common LCM

For $p>7$, the restricted fiber with $p$ absent from the common LCM requires $F(x),F(y)$ to be units. Modulo 11 the only possible nonzero values of $F$ are $2,5,6,9$. Comparison of the dilates $aF(y)$ and $bF(x)$ forces 11 into both LCMs for
\[
 4/3,\quad 5/3,\quad 2,\quad 12/5,\quad 5,\quad 6,\quad 15/2,\quad 20,\quad 60 .
\]
Every other ratio has a smooth unit solution at 11. For every ratio, every prime above 11 admits a smooth unit solution.

Here is a finite certificate for the last assertion. The critical-value resultant is
\[
 \operatorname{Res}_T(F'(T),F(T)-z)
 = D(z^2),\quad D(s)=823543s^3-8131898880s^2+5276639821824s-619173642240000.
\]
For each ratio let $R=|\operatorname{Res}_s(D(s),a^6D(b^2s/a^2))|$. All 22 results are nonzero. At a prime $p>1100$ outside $R$, the projective degree-seven curve $aF(y)=bF(x)$ is smooth. An affine singularity would have both partial derivatives zero and a common squared critical value, and the partial derivatives at infinity cannot both vanish. The smooth plane curve is geometrically integral by Bézout and has genus 15. The Hasse–Weil lower bound $p+1-30\sqrt p$ exceeds 56. At most 49 affine points have vanishing products, and at most seven are at infinity. A remaining smooth affine point lifts to a unit solution. This also gives integral points away from the zero-product locus at all sufficiently large primes. [Hasse–Weil bound, via the Weil conjectures](https://numdam.org/articles/10.1007/BF02684373/)

The program checks each prime through 1,100 by exhaustive residue enumeration. After removing those primes from each resultant, it verifies an exact product of integer factors, and for each such factor $M$ an explicit affine solution modulo $M$ with $\gcd(F(x)F(y)F'(x),M)=1$. This certifies smooth unit lifts at **every** prime divisor of $M$ without requiring primality of $M$. The exact witness table comes with the packet.

## All overlapping equalities

For $1\le g=y-x\le6$ and $x\ge256$,
\[
 \frac{F(x+g)}{F(x)}\le(1+6/253)^7<6/5,
\]
whereas $6/5$ is the smallest possible increasing defect ratio. Checking the original LCMs at $4\le x<256$ therefore exhausts overlapping positive blocks at every height. The full list consists of the adjacent pairs of centers
\[
 (6,7),(8,9),(10,11),(17,18),(24,25),(31,32),(38,39).
\]
The ratios in this order are $10/3,12/5,2,3/2,4/3,5/4,6/5$. For six ratios a single rational zero-grid pair also matches the required defect valuations simultaneously at $2,3,5$, as witnessed by $a|D_j|=b|D_i|$. Every ratio has the separate nonzero local families proved above. The disjoint global collision problem remains open in this calculation.

## Reproduction

The residue and Hensel program uses the Python standard library. The resultant computation additionally uses SymPy. From this directory run

    sha256sum -c MANIFEST.sha256
    python3 local.py | cmp - local.json
    python3 unit_primes.py | cmp - unit_primes.json

The Lean module imports the previously checked project sources `GeneralDefect` and `PeriodicDefect`. Their source and object hashes, the pinned compiler run and the axiom output accompany its separate manifest.
