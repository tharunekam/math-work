# All polynomial abscissas in the two published four-input families

The two families from Andrej Dujella's July 6 and July 9 updates on MathOverflow each have exactly the four published positive polynomial inputs. Their other polynomial abscissas over $\mathbb Q[k]$ are $0$ and $-1$. The coefficient and mark formulas are those in exact.py and FamilyNotes.md. [Original problem and attributions](https://mathoverflow.net/questions/511399)

| Family | Positive polynomial abscissas, with $z=k^2$ |
| --- | --- |
| Sadowski | $z+1$, $k(k-1)(z-k+2)$, $k(k+1)(z+k+2)$, $z^3+2z^2+z-2$ |
| Andrašek | $z-5$, $z-1$, $z^2-2k^3-3z+6k-1$, $z^2+2k^3-3z-6k-1$ |

Positivity is understood for sufficiently large positive $k$. These formulas do not limit the points that may appear at one specialization.

Use the degree and norm proof in ../b18-unit/ChangingSections.md with the coefficients replaced by the specified $b,c$. In both cases $bc$ has square leading coefficient one and degree ten. The base set contains infinity and roots of $b,c,b-1,c-1,c-b$. Its size is at most 27 for Sadowski and 22 for Andrašek, using $b\mid c-1$. Riemann–Hurwitz applied to the ratio of the square-root differences bounds every nonconstant generic abscissa by degree 100 or 80 respectively. Both pair products have even degree, hence the squarefree twist $\delta$ must have even degree. The full square then also forces even $\deg x$.

For Sadowski the possible monic odd factors of the pair product lie among $k^2+1,k^2+2,k^3+k-1,k^3+k+1$ by $c-1=b(k^3+k-1)(k^3+k+1)$. The finite norm supports come instead from the two quartics in $c-b=(k^4+k^2-1)(k^4+3k^2+3)$, with eight geometric roots. For Andrašek the twist factors are $k,k^2-3,k^2+k-1,k^2-k-1,k-2,k+2$, as $b=(k^2+k-1)(k^2-k-1)$, $b-1=k^2(k^2-3)$ and $c-1=b(k^2-4)$. Its norm supports come from $c-b=(k^3-4k-2)(k^3-4k+2)$. These listed twist factors are irreducible by their discriminants or the rational-root test. All relevant roots of $c-b$ are simple and unramified.

For each twist impose the local norm orders at every irreducible residue factor of $c-b$. At infinity use $h=d+10$ and cancel the degree-$h$ Laurent series down to $2\deg c+1-h$ inclusive. The procedure is the same rank-and-Hensel argument as in ChangingSections.md. All residual candidates have full column rank, so after matching the known sections there can be no second rational solution in any surviving system. The exact modular counts are 11016 systems, 10974 contradictions at each of 1013 and 1097 for Sadowski; and 11808 systems, 11797 contradictions at each of 1009 and 1033 for Andrašek. Testing $\delta(x+1)$ for a polynomial square reduces the candidates to the stated marks and $-1$. The verifier checks the actual reduced coefficient lists at both primes.

There is also a partial result on inputs recurring at infinitely many integer parameters. Suppose the pair product has one of these same fixed-support twists and $\delta(x+1)$ has odd squarefree degree at most two. The degree bound from the square-root-difference ratio increases by eight: include the two possible additional places, and select leading signs on at least one fourth of the total degree above infinity, as in ../b18-unit/InfiniteSpecializations.md. The resulting catalog through degree 108 or 88 gives 45 or 12 modular candidates. For every additional candidate the odd-part degree of $\delta(x+1)$ at a good prime exceeds two, which excludes infinitely many integral square specializations by Siegel's theorem. This recurring-mark conclusion is restricted to the listed twists.
