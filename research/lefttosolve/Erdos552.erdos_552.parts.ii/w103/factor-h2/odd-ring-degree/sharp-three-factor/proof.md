# Exact degree for an infinite family of odd product-ring lifts

Let F be a finite field of odd cardinality r, and let R = F₃ × F. Among full multiplication-table lifts on R² whose class relation is a simple graph on R, the largest possible minimum degree of a quadrilateral-free lift is exactly r+3. The explicit construction attains this value regularly on 9r² vertices.

This is a mathematical proof with deterministic finite replay. Native Lean verification of this extension is pending. The general multiplication-table matching lift and the common-neighbor collision identity are reused from the earlier W103 ring work. At r=3, this recovers the product-ring instance of the previously studied 81-vertex, degree-six example. The three-neighborhood upper bound specializes the earlier odd-ring degree argument. [Earlier checked ring source](https://github.com/tharunekam/math-work/blob/0c746ddae258748be52eab0268ac2b5bf1dccac1/research/math-fleet/workers/w103-ring-sharp/RingCoreNative.lean) [Earlier degree inequality](https://github.com/tharunekam/math-work/blob/a65a7b141f2892a99395fbf5ba0d7287601f2eec/research/lefttosolve/Erdos552.erdos_552.parts.ii/w103/factor-h2/odd-ring-degree/proof.md)

## Class graph

Write a class label as i=(a,b), where a∈F₃ and b∈F. Set D={0,1,−1}⊂F. Odd cardinality ensures that these three elements are distinct. Indeed, if 1=−1, addition by 1 is a fixed-point-free involution of the finite set F and its cardinality is even.

Define the bijection f from D to F₃ by f(0)=0, f(1)=1 and f(−1)=−1. In particular f(−u)=−f(u).

For labels i=(a,b) and j=(c,d), define E(i,j) by the following rule.

- If b−d∈D, require a−c≠f(b−d).
- If b−d∉D, require a−c=0.

Negation preserves D and its complement, and f respects negation. Thus E is symmetric. At i=j, both differences are zero and the first rule fails, so E is irreflexive.

For a fixed i, each of the r−3 values of d with b−d∉D supplies one value of c. Each of the three exceptional values supplies two values of c. Every class row therefore has degree (r−3)+2·3=r+3.

## Multiplication-table lift

Vertices are pairs (i,x)∈R×R. Join (i,x) to (j,y) when E(i,j) holds and x+y=ij in R. Symmetry follows from commutativity of R. Irreflexivity follows from the class graph. Each neighbor class j supplies precisely one neighbor, with y=ij−x, so the lift is regular of degree r+3.

Suppose distinct lift vertices (i,x) and (j,y) have common neighbors (s,u) and (t,v). Their four adjacency equations imply

$$
(i-j)(s-t)=0.
$$

If i=j, either common-neighbor equation gives x=y, contradicting the distinct centers. If s=t, the equations give u=v. It therefore suffices to prove that two distinct class labels i,j cannot have two distinct common class neighbors s,t satisfying the displayed identity.

Write i=(a,b), j=(a′,b′), s=(c,d) and t=(c′,d′).

### Both center coordinates differ

Field cancellation in both coordinates forces c=c′ and d=d′.

### Equal first coordinates

Suppose a=a′ and b≠b′. Field cancellation forces d=d′. For a fixed d, each row allows either a singleton or a two-element set of possible c-values. If either difference b−d or b′−d lies outside D, the common choices form a subset of a singleton.

If both differences lie in D, they are distinct. Injectivity of f makes the two excluded residues a−f(b−d) and a−f(b′−d) distinct. The complements of two different singleton sets in F₃ intersect in exactly one element. Thus c=c′.

### Equal second coordinates

Suppose b=b′ and a≠a′. Field cancellation forces c=c′. For a common class neighbor with this first coordinate, a difference b−d outside D would require both a=c and a′=c. Hence b−d lies in D.

Its f-value must avoid the two distinct residues a−c and a′−c. There is exactly one remaining residue in F₃, so injectivity of f determines b−d and therefore d uniquely. Thus d=d′.

Every pair of distinct lift vertices has at most one common neighbor. This proves quadrilateral-freeness.

## Matching upper bound for every class graph

Let E now be any symmetric irreflexive class relation on R whose full multiplication-table lift is quadrilateral-free. Suppose every class row has at least k neighbors. Fix b∈F, and let N₀, N₁ and N₂ be the class neighborhoods of (0,b), (1,b) and (−1,b).

For two of these rows i,j, at most one common class neighbor can have any fixed first coordinate. Otherwise distinct common neighbors s,t would have the same first coordinate. Since i and j have the same second coordinate, one has (j−i)(s−t)=0 in R. The two lift vertices

$$
(i,0),\qquad (j,(j-i)s).
$$

then have the distinct common neighbors

$$
(s,is),\qquad (t,it).
$$

The second adjacency equation follows from (j−i)(s−t)=0. Irreflexivity of E ensures that all four lift vertices are distinct. This contradicts quadrilateral-freeness.

There are three possible first coordinates, so every pairwise intersection of N₀,N₁,N₂ has cardinality at most three. Three-set inclusion-exclusion gives

$$
\begin{aligned}
3r&\ge |N_0\cup N_1\cup N_2|\\
&\ge |N_0|+|N_1|+|N_2|-|N_0\cap N_1|-|N_0\cap N_2|-|N_1\cap N_2|\\
&\ge 3k-9.
\end{aligned}
$$

Consequently k≤r+3. The constructed graph realizes equality. The class relation and its full lift have identical minimum degrees, which proves the claimed extremal statement.

## Finite replay

Run `node verify.mjs`. It constructs every edge of each full lift for F₃,F₅,F₇,F₉,F₁₁ and F₁₃, checks the field operations, verifies the class graph and the lift, and enumerates all unordered pairs in every vertex neighborhood. A repeated pair would exhibit two distinct common neighbors. The script also verifies equality in the three-row inclusion-exclusion bound for every fixed second coordinate.

F₉ is represented as F₃[T]/(T²+1), with each element encoded by its two coefficients. The replay uses no probabilistic sampling. The output is retained in `finite-checks.json`. An independent mathematical review checked all collision cases, the required characteristic hypothesis and the matching upper bound.
