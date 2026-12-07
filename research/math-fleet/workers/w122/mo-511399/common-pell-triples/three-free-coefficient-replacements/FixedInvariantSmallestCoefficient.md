# Every positive chart in 45 fixed j-invariants with bounded smallest coefficient

For each of twelve five-input source curves, consider every primitive positive integer coefficient chart (a,b,c) with the same elliptic j-invariant and a≤64. The second and third coefficients are unrestricted, as are all positive integral inputs. The result is 429 charts. Of these, 409 have no positive input, eight have one, and the original twelve have five. The largest enumerated c is 95,657,821,135.

For the 33 distinct four-input j-invariants specified in the data, the analogous search with a≤32 gives 317 charts. Exactly 272 have no positive input, twelve have one, two have two, and 31 have four. The two models with exactly two inputs are (13,27,58) at 8 and 194, and (5,36,128) at 8 and 2040. The largest enumerated c is 3,936,153,600. The two lists of j-invariants are disjoint.

| Source j-invariants | Bound on a | Primitive charts | Complete square classes | Positive input/ordinate pairs |
| --- | ---: | ---: | ---: | ---: |
| Twelve five-input sources | 64 | 429 | 686 | 68 |
| Thirty-three four-input sources | 32 | 317 | 638 | 140 |

The computation includes both real root orders associated with a j-invariant. It ranges over all rational twists that admit such a primitive positive chart. The chart bound applies only to its smallest coefficient. Every nonprimitive positive chart divides down to a primitive triple, sending each positive input x to gcd(a,b,c)·x, so the same upper bounds on multiplicity apply to nonprimitive models with the stated coefficient bound.

## Recovering every chart

The monic split model attached to a positive triple has roots 0,c(b−a),b(c−a), in that order. For example this follows by X=abc·x+bc and Y=abc·y. Write p/q=c(b−a)/(b(c−a)) in lowest terms. In the Legendre formula put w=(p/q)(1−p/q). Then j=256(1−w)³/w², strictly decreasing for 0<w≤1/4. Thus another sorted root ratio gives the same j exactly when it is p/q or (q−p)/q. This argument works independently of the rational twist class.

For a selected orientation let k=q−p. The cross-multiplied shape equation for a prospective chart is

    c(qa−kb)=pab.

In particular qa−kb is positive. The factorization

    (qa−kb)(pa+kc) = pq a²

has finite positive factor pairs at each fixed a. Conversely let de=pqa² with 0<d<pa. Take b=(qa−d)/k and c=(e−pa)/k. Require b,c integral, a<b<c and gcd(a,b,c)=1. These are precisely all the primitive charts with this orientation and smallest coefficient a. The verifier explicitly checks the resulting root ratio for every row. All divisor arithmetic uses exact integers.

The first implementation independently applied the form c=pab/(qa−kb), switching between all potential integer b and divisors of pqa² by whichever list was smaller. The published verifier uses only the full positive factor-pair enumeration and produced exactly the same 429 and 317 coefficient triples. The twelve and 33 original triples are retained as the lists defining the two sets of j-invariants. Each oriented shape is reduced and checked for duplicates.

## Full positive input lists

For each primitive model, the unchanged genericCover procedure from sadowski-special-fibers tests every admissible square-class triple and certifies its complete positive inputs by its generalized Pell-orbit and congruence arguments. The data preserve the literal solver record on each of the 746 models. Run `node verify-fixed-j-smallest-coefficient.mjs` to regenerate the complete unrestricted coefficient lists, repeat every fixed-curve solve, compare all terminal receipts, and check every positive ordinate directly. The bounds in the two rows do not impose a bound on the first marked value ax.

## An alternative hypothesis on one positive input

Across the same twelve five-input j-invariants, suppose one positive input has ax≤40,000. Here a,b,c are unrestricted. There are exactly 35 eligible primitive charts. The twelve original charts each have exactly five positive inputs globally, and each of the other 23 charts has exactly one. The computation recovers 70 chart/input incidences satisfying the stated bound and 83 inputs after completing the unrestricted fibers. Consequently a hypothetical six-input primitive chart in these twelve j-invariants must have a≥65 and must satisfy ax≥40,001 at every positive input.

Substitute m=ax, n=bx, v=cx in the same shape equation, obtaining v=pmn/(qm−kn). For each 1≤m≤40,000 list integers n>m with positive D=qm−kn. Either sweep n directly or list D among the positive divisors of pqm² smaller than pm, retaining D≡qm modulo k. The identity D(p m+k v)=pqm² proves completeness of the divisor option. Require integral v and a square (1+m)(1+n)(1+v). Each surviving triple gives exactly one primitive chart, with x=gcd(m,n,v) and coefficients (m/x,n/x,v/x). All 24 oriented-ratio passes gave 4,384,506 integral (m,n,v) candidates before the square test. The modulus filters are followed by integer square roots.

Run `node verify-marked-factor-bound.mjs` to reproduce the 24 searches and the 35 unrestricted fiber certificates in `fixed-j-marked-factor.json`.
