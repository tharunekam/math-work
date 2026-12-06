# Stability from the number of failed mixed equalities

Use the finite field, cubic moment curve, deleted parameter set R, and surviving curve E from [MomentCurveGraftRigidity.md](MomentCurveGraftRigidity.md). Put t=|R| and
```
L=(q−3−2√q)/4−2t > 0.
```
Let F be any n≥32 distinct old vertices, without a B₃ assumption. Join f,g when (f+2E)∩(g+2E) is empty, and let M count the *unordered* old pairs failing this test. If M≤n²/256, then some full vertical line or some translate of ±G contains r old vertices with
```
n−r ≤ 8M/n,       (n−r)(r−3) ≤ M.
```
In the curve case at most (1+√(1+8M))/2 of the r corresponding parameters survive the deletion. In particular if M=o(n²), all but o(n) old vertices lie on a single vertical line or are obtained from deleted parameters by a single translation or reflected translation. The near-curve conclusion with no surviving parameters outside the error has at most 8M/n+(1+√(1+8M))/2 exceptions.

Each failing old pair produces at least L distinct equalities between triples consisting of one old and two new sites. For a nonsecant this follows from the Hasse count and deletion estimate. A surviving secant has |E| representations, obtained by adding any common surviving curve parameter; distinct common parameters give distinct representations. Thus the same bound holds with M replaced by J/L where J is the total number of such unordered collision pairs of triples, provided J/L≤n²/256. Repetitions of a new summand are included.

## A large vertical line or translated curve

Choose f₀ with at most 2M/n incident failures. It has at least n−1−2M/n good neighbours. Those with the same first two coordinates are vertical neighbours. If they number n/4 or more, choose their vertical line. Otherwise the remaining s good neighbours number at least n−1−2M/n−n/4≥(7/10)n. They have distinct first two coordinates, since the secant lift over (A,B) with A≠0 is unique. Represent each by its directed γ(u)−γ(v) from f₀. For two neighbours to be good, the same-head or same-tail rule from the exact theorem is necessary. The rule follows from B₃ cancellation, independently of the field discriminant estimate.

Let Δ be the maximal count of these directed pairs sharing a given head or sharing a given tail. Each of the s pairs has at most 2Δ−2 compatible companions. Its other neighbours form failed pairs, so M≥s(s+1−2Δ)/2. It follows that Δ≥(s+1−2M/s)/2>n/3. These Δ vertices and f₀ are contained in a single translate of G or −G. In either case we have found a full carrier C with |F∩C|=r≥n/4.

## Outsiders and the sharp first-order error

A vertex outside a vertical line has at most one good neighbour on that line: a required secant over the fixed first two coordinates has at most one admissible third coordinate.

For an outsider x to a translate of G, write the translate as b+G. A secant from x to b+γ(s) gives x−b=γ(s)+γ(u)−γ(v). Since x−b∉G there is no cancellation. For a fixed value, B₃ gives at most one unordered positive pair {s,u} and one negative parameter v in such a proper signed representation. Thus at most two sites on b+G are possible secant neighbours. At most one more is a vertical neighbour, because the first coordinates of the curve parameters are distinct. The reflected case follows by negation. Hence every outsider has at least r−3 failures against F∩C. Counting across the cut gives (n−r)(r−3)≤M. Since n≥32 and r≥n/4, one gets n−r≤8M/n. For M=o(n²) this refines to n−r≤(1+o(1))M/n.

Within a curve carrier, every two surviving parameters determine a secant in 2E−2E, regardless of the sign of the translate. Thus their count k satisfies k(k−1)/2≤M. This proves the bound on the additional exceptions.

For integer B₃ sets the exact clique classification for the difference graph appears as Claim 2 in Girão, Illingworth, Powierski, Savery, Scott, Tamitegama and Tan, *Induced subgraphs of induced subgraphs of large chromatic number*. Their integer result gives the translation or reflection alternative for exact cliques. Here the additional vertical case, exceptional deleted secants, and mixed-collision estimates come from the finite-field moment calculation. [Claim 2](https://people.maths.ox.ac.uk/savery/Papers/inducedinduced.pdf#page=8)
