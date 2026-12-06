# One four-variable Steiner equation defines coplanarity

In every Steiner geometry whose noncollinear triples generate 13-point planes a single equation in the original multiplication recognizes whether four points are coplanar. It holds on all 57,122 labeled assignments in the two STS(13) models. On every ordered quadrangle of any hypothetical (133,3,13) geometry it fails. This realizes the minimum distinguishing arity from the [local variety theorem](../LOCAL_VARIETY.md).

## The explicit term

Write R(p,q;x) for the [line-word term](../README.md) acting on x. If p and q are distinct, its action is the three-cycle (p,q,p*q). If they coincide its action is the identity. All constructions below use only multiplication of the displayed variables. The word and the tables of indices specify a finite straight-line representation of an ordinary term.

Starting with p₀=a, p₁=b, p₂=c, append pᵢ*pⱼ for each pair [i,j] in the parameters array of [program.json](program.json). This gives 16 parameter terms in three variables. For each of the 25 stage lists, apply its indicated R(pᵢ,pⱼ) permutations successively in list order and denote the resulting permutation by σ. Replace the current value y by y*σ(y). Start with y=d and call the final value C(a,b,c;d). The stages use 274 line-word calls.

Define

```
u = R(a,b;c)
v = (c*a)*(a*b)
r = C(a,b,c;a)
s = u*(v*r)
k = C(a,b,c;d)
F = R(r,s; R(r,k; R(s,r; R(k,r; r))))
```

The equation is **F=r**.

## Why it detects the plane

If a,b,c are noncollinear, their generated plane P is one of the two local models. For every one of the 3,120 labeled generating triples in the two tables, the complete 25-stage map C on the thirteen arguments has image of size exactly one. Its value is r. On an exterior argument d every parameter pᵢ belongs to P, so every stage permutation fixes d. Each update gives d*d=d. Hence the same term collapses P to r and fixes its entire exterior pointwise.

If a=b, both u and v equal c. If a and b are distinct and c lies on their line, label the line by F₃ with x*y=−x−y. Both u and v equal c−a+b. Thus u=v and s=r. For a noncollinear triple, u=c because R(a,b) is supported on the line. The equality v=c would imply a*b=(c*a)*c=a, contradicting a≠b. Therefore u≠v. The equality u*(v*r)=r would imply u*r=v*r and then u=v. This proves s≠r for a noncollinear triple.

Let A=R(r,s) and B=R(r,k). The displayed term F is the commutator ABA⁻¹B⁻¹ applied to r. If a,b,c are collinear, A is the identity. If they are noncollinear and d is in P, k=r and B is the identity. In each case F=r. For a noncollinear triple and d outside P, k=d. The support of A is a line in P containing r, while the support of B is a line meeting P only at r. The commutator of (r s t) and (r d e) takes r to s. Therefore F=s≠r. A collinear triple and any fourth point always lie in a plane in a geometry of size at least thirteen. This proves the claimed equivalence for every ordered tuple.

## Independent finite checks and a projective calibration

[verify.cjs](verify.cjs) reconstructs both Steiner operations from their block tables, checks the ternary guard and ranks of every unary collapse, and evaluates F=r on all 13⁴ assignments in each model. The [receipt](receipt.json) records 1,560 rank-one and 637 rank-thirteen maps in each table. The antecedent classification and the literal line-word evaluations are checked separately in the [parent packet](../README.md).

The same verifier evaluates the full original permutation word on all 3,375 point instances in the known projective Steiner system PG(3,2). Its points are nonzero four-bit vectors, with the distinct-point product given by XOR. On the ordered basis (1,2,4,8), C collapses the seven-point Fano plane spanned by 1,2,4 to 6 and fixes points outside it. The left side F is 2 and the right side is 6. Thus this is a concrete failed equation in an independently specified complete Steiner system.

In fact the equation also recognizes coplanarity in all binary projective spaces with nonzero vectors as points. On a physical line the same word gives its three-cycle. On each exterior affine four-set the three line translations act as additions, so the second word stage is the identity there. All noncollinear triples span a Fano plane, and a change of basis transfers the displayed seven-point calculation to each one. The preceding commutator argument then applies verbatim.

This produces an exact coplanarity test and an explicit identity separating larger locally STS(13) systems from the two local algebras. It supplies no larger locally STS(13) example.
