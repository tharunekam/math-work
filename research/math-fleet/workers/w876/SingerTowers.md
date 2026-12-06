# Scale limits for nested and translated Singer rulers

Write \(v=q^2+q+1\) and \(k=q+1\), where \(q\) is a prime power. A Singer ruler is a cyclic set of \(k\) labels in which every nonzero directed difference occurs once. The natural finite-field tower does preserve the smaller ruler as projective labels when the extension degree is coprime to three. The integer dilations in that inclusion, and the interval discrepancy of any individual perfect ruler, constrain two ways of using it for the infinite Sidon problem. [Singer's construction](https://doi.org/10.1090/S0002-9947-1938-1501951-4)

## The exact projective inclusion

Take \(Q=q^r\) for an integer \(r\ge2\) and write \(V=Q^2+Q+1\). Inside \(\mathbb F_{q^{3r}}\), the subfields \(\mathbb F_{q^3}\) and \(\mathbb F_Q\) intersect in \(\mathbb F_{q^{\gcd(3,r)}}\). For \(3\nmid r\) the natural map

\[
 \mathbb F_{q^3}^\times/\mathbb F_q^\times
 \longrightarrow \mathbb F_{Q^3}^\times/\mathbb F_Q^\times
\]

is therefore injective. On \(x\in\mathbb F_{q^3}\), the three powers \(x,x^Q,x^{Q^2}\) are the three conjugates \(x,x^q,x^{q^2}\), counting multiplicity. Their sums agree in every characteristic. The larger trace-zero ruler intersects the image subgroup in precisely the smaller trace-zero ruler. This uses the nonzero trace map on each separable finite extension, including characteristic three, where the trace of the scalar one is zero. If \(3\mid r\), the smaller field lies inside the larger scalar field and the map is trivial. In that case \(Q\equiv1\pmod v\), hence \(V\equiv3\pmod v\) and even the abstract cyclic group of order \(V\) has no subgroup of order \(v\).

## Integer spacing in the inclusion

For \(3\nmid r\), let \(g=V/v\). The unique subgroup of order \(v\) consists of the multiples of \(g\). Thus on exponent labels every such embedding is \(i\mapsto gu i\bmod V\) for a unit \(u\) modulo \(v\). An affine unit change upstairs puts all embedded old labels in one residue class modulo \(g\). Their ordinary positive differences are distinct multiples of \(g\), for every choice of cyclic cut and every thinning.

If \(s\) embedded marks lie in an ordinary interval of diameter \(W\), then \(W\ge g\binom s2\). In particular, the full small ruler requires diameter at least \(g\binom{q+1}2=(V-g)/2\). The smallest possible extension degree is two. There \(g=q^2-q+1\), and every larger degree only increases \(g\). Since \(g\ge3v/7\) for \(q\ge2\), a diameter bounded by \(Cv\) contains at most \((1+\sqrt{1+56C/3})/2\) embedded marks, uniformly in \(q,r\). Hence translating the embedded old ruler cannot preserve an unbounded old Sidon block at its original integer scale. For degree two, \(\log V /\log v\to2\); already this degree skips a number of dyadic levels comparable to \(\log v\).

## A uniform interval bound at one modulus

For every interval \(I\) of \(L\) cyclic sites, every affine unit image \(R'\) of a perfect Singer ruler, and \(q\ge2\),

\[
 \left|\,|R'\cap I|-\frac{kL}{v}\right|
 \le \sqrt q\,H_{(v-1)/2}
 \le \sqrt q\,(1+\log v).
\]

Indeed, for a nontrivial additive character \(\chi\), expanding the squared modulus gives \(\left|\sum_{a\in R'}\chi(a)\right|^2=k+\sum_{d\ne0}\chi(d)=k-1=q\). At frequency \(h\ne0\) the interval sum is a geometric progression bounded in modulus by \(1/|\sin(\pi h/v)|\le v/(2\min(h,v-h))\). The principal term in Fourier inversion is \(kL/v\). Summing the remaining bounds and dividing by \(v\) gives the harmonic number because \(v\) is odd.

Fix \(a,c,\epsilon>0\). For all sufficiently large \(v\), any interval with \(L\ge v^{1/2+\epsilon}\) and at least \(a\sqrt L/(\log v)^c\) marks must have

\[
 L\ge\frac{a^2v^2}{4k^2(\log v)^{2c}}
 \ge\frac{a^2v}{8(\log v)^{2c}}.
\]

In fact \(\sqrt q(1+\log v)=o(\sqrt L/(\log v)^c)\) uniformly on that range and \(k^2\le2v\). Thus among lengths \(L\ge v^{1/2+\epsilon}\), only the terminal \(2c\log_2\log v+O_a(1)\) dyadic levels can have this occupancy. This complements the simultaneous lower bound for one shift in `AlignedRulers.md`. In particular, for every fixed \(1/2<\theta<1\) and \(L=\lfloor v^\theta\rfloor\), every affine image, every cyclic interval of that length and every subset of the image have \(o(\sqrt L/(\log v)^c)\) marks. The same conclusion holds with \(\log L\) in the target since these logarithms differ by a bounded factor here. The estimate concerns a single modulus, including choices of a different affine image at each cutoff. Combining unrelated rulers or using other encodings remains a separate question.

## Two small tower checks

In each row use the common field model \(T^6=T^5+1\) over \(\mathbb F_q\), with \(Q=q^2\). In these two cases the successive powers of \(T\) run through all \(q^6-1\) nonzero field elements. The small projective generator comes from \(T^{q^3+1}\). The final two columns optimize over every affine unit and cyclic cut upstairs. Width \(v\) means \(v\) consecutive sites.

| \(q\) | \(v,V,g\) | Smaller trace-zero labels | Their labels upstairs | Minimum full diameter | Maximum in width \(v\) |
| ---: | --- | --- | --- | ---: | ---: |
| 2 | 7, 21, 3 | 1, 2, 4 | 9, 15, 18 | 9 | 2 |
| 3 | 13, 91, 7 | 0, 1, 3, 9 | 0, 28, 70, 84 | 42 | 2 |

The following standalone Python checks the two exact trace intersections and the four extrema.

```python
from math import gcd

for q in (2, 3):
    x = (1, 0, 0, 0, 0, 0)
    powers = []
    for _ in range(q**6 - 1):
        powers.append(x)
        x = (x[5], x[0], x[1], x[2], x[3], (x[4]+x[5]) % q)
    assert x == powers[0] and len(set(powers)) == len(powers)

    def trace_zero(e, f):
        terms = [powers[e * f**i % len(powers)] for i in range(3)]
        return all(sum(coords) % q == 0 for coords in zip(*terms))

    Q = q*q
    v, V = q*q+q+1, Q*Q+Q+1
    d, g = q**3+1, V//v
    small = [i for i in range(v) if trace_zero(d*i, q)]
    lift = {d*i % V for i in small}
    assert lift == {i for i in range(0, V, g) if trace_zero(i, Q)}
    assert (small, sorted(lift)) == {
        2: ([1, 2, 4], [9, 15, 18]),
        3: ([0, 1, 3, 9], [0, 28, 70, 84]),
    }[q]
    copies = [[(a*i+t) % V for i in lift] for t in range(V)
              for a in range(1, V) if gcd(a, V) == 1]
    assert min(max(row)-min(row) for row in copies) == {2: 9, 3: 42}[q]
    assert max(sum(x < v for x in row) for row in copies) == 2
```
