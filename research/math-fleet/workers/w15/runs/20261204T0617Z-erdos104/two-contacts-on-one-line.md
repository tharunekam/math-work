# Two contacts on a fixed line and an arbitrary third site

For n distinct sites in the real plane and any fixed line ℓ, the number M of distinct unit circles with two contacts on ℓ and a third site anywhere in the set satisfies

    M = O_ε(n^(15/8+ε))       for every ε>0.

The constant is uniform in ℓ, the sites and their separations. A unit circle meets a line in at most two points, so the third site lies off ℓ. The theorem does not estimate circles with only one contact on ℓ.

If s of the n sites are on ℓ, the unbalanced estimate is

    M = O_ε(s n^(7/8+ε) + s^(7/6) n^(2/3) + s^(3/2) + n√s).

## A correspondence for an off-line site

Move ℓ to the real axis and denote its site coordinates by A. Choose once for each counted circle its off-line witness z=(a,b), and regard the two line contacts x,u as the endpoints of a single undirected edge labelled by z. Let B=b². Necessarily 0<B<4, since at height 2 a unit circle meeting the axis must be tangent to it. The formula for a triangle's circumradius, with twice-area |b||x−u|, gives

    ((x−a)²+B)((u−a)²+B)=4B.

Fold the labels (a,b),(a,−b) to the same pair (a,B); at most two actual labels are identified. At a fixed x each folded label has degree at most four in this multigraph, since x and each actual off-line witness lie on at most two unit circles. The total number of ordered walks x,u,y of length two, with their two edges distinguished, is Σ_u deg(u)²≥4M²/n. Those with identical folded labels number O(M) by the uniform degree bound for each label at each u.

For a walk with distinct folded labels (a,B),(c,D), define

    R_(a,B)(v)=4B/((v−a)²+B)−B.

The equations for the middle site are (u−a)²=R_(a,B)(x) and (u−c)²=R_(c,D)(y). Their composition gives one plane curve in x,y for each ordered label pair. We verify irreducibility over the complex numbers, bounded multiplicity of the parameterization, and the dimension of its coefficient family.

## Distinct projections to the line

Suppose a≠c. Over C(u) the extensions obtained by adjoining x−a and y−c are quadratic, with square classes R_(a,B)(u) and R_(c,D)(u). The former has simple nonreal poles at a±i√B and simple real zeros at a±√(4−B); the latter has the corresponding values with c,D. The nonreal pole a+i√B is neither a zero nor a pole of the second function. Their two square classes are therefore nontrivial and independent. The fiber product over u has a unique dominating irreducible curve whose function field K is their degree-four compositum. The coordinate relations have no extraneous real solutions on finite denominator poles since B,D>0.

Write s=c−a. Subtraction gives 2s(u−a)=s²+R_(a,B)(x)−R_(c,D)(y). Thus K=C(x,y). Its degree over C(x) is four, since C(x,u) has degree two over C(x) by the first correspondence's symmetry, and K has degree two over C(x,u). The same holds over C(y). The irreducible plane equation of the image therefore has bidegree (4,4).

Explicitly set T=(x−a)²+B and V=(y−c)²+D. The polynomial

    [s²TV+(4B−BT)V−(4D−DV)T]² − 4s²(4B−BT)TV²

vanishes on the image. It is nonzero, as on setting T=0 the surviving term is (4BV)². It has bidegree at most (4,4). By the preceding exact bidegree it is the irreducible image equation up to a nonzero scalar. Every actual walk of the given labels yields a point of its real locus.

The two coordinate projections of the normalization of this image recover finitely many possible labels, uniformly. The degree-two projection C(x,u) to the x-axis ramifies at a±i√B. Ramification indices multiply in a tower, so the degree-four x-projection of the normalization with field K also branches at these values. Likewise the y-projection branches at c±i√D. There are uniformly boundedly many branch values for either projection: the plane degree is at most eight, its normalization has genus at most 21, and Riemann–Hurwitz bounds the total ramification of a degree-four map by 48. Each possible upper-half-plane branch value specifies at most one real pair (a,B) or (c,D). Each distinct image curve consequently comes from O(1) ordered folded-label pairs.

## Coincident projections and unequal heights

Now let a=c and B≠D, still with B,D∈(0,4). Set X=(x−a)² and Y=(y−a)². The squared middle-site coordinate is f_B(X) for the Möbius involution f_B(X)=4B/(X+B)−B, and Y=f_D(f_B(X)). With Δ=D−B, write

    A₀=D(4/Δ−1),    E₀=B(4/Δ+1),    Y=(A₀X−BD)/(X+E₀).

Both A₀ and E₀ are nonzero since 0<|Δ|<4. The Möbius map is invertible, so its finite nonzero zero and pole are distinct. After substituting X=(x−a)², the rational function has two simple poles and cannot be a square in C(x). Hence

    (y−a)²((x−a)²+E₀)−A₀(x−a)²+BD

is irreducible in C[x,y]: it is primitive in y and irreducible over C(x). It has bidegree (2,2), distinct from that of the previous family. Its x²y² coefficient is 1, and its x y² coefficient is −2a. After recovering a, the remaining coefficients determine A₀,E₀,BD. Since B+D=4−(A₀−E₀), the ordered pair B,D has at most two possibilities. This supplies the required multiplicity bound even for arbitrarily many off-line sites above the same projection.

## Incidence count

There are at most n² distinct composed curves and n² points (x,y)∈A². A point, one curve, and one of its boundedly many ordered label pairs support O(1) walks: from x the first label offers at most four actual edges, and from its identified middle site the second at most four.

Both curve families have bounded algebraic complexity and dimension at most four in projective polynomial-coefficient space. In the unequal-projection case the displayed coefficient vector is polynomial of bounded degree in a,B,c,D. Its projective image has Zariski closure of dimension at most four and bounded degree, as follows by taking the closure of the graph of this fixed polynomial-coefficient map and projecting. In the equal-projection case the analogous coefficient vector is rational in a,B,D on Δ≠0 and denominators can be cleared. One can apply the incidence theorem separately to the two families. All the distinct retained curves are absolutely irreducible, so no two share an irreducible component.

Sharir–Zahl's Theorem 1.3 gives, for m points and N curves in a fixed s-dimensional bounded-complexity family, an incidence bound

    O_ε(m^(2s/(5s−4)) N^((5s−6)/(5s−4)+ε) + m^(2/3) N^(2/3) + m + N).

At m,N≤n² the exponent from the first term increases with s and is at most 11/4+2ε at s=4. The remaining terms cost O(n^(8/3)). A zero-dimensional family, if encountered, contributes only O(n²). Together with the equal-label walks this gives 4M²/n≤O_ε(n^(11/4+2ε))+O(M), hence M=O_ε(n^(15/8+ε)).

For the unbalanced statement now write s=|A|. The number of incidence points is at most s². The four-parameter first term is O_ε(s n^(7/4+2ε)). The three-parameter first term is O_ε(s^(12/11)n^(18/11+2ε)), which is no larger for 1≤s≤n. The displayed coefficient families have dimensions four and three respectively: each parameter domain contains a nonempty open real set and the proved parameter fibers are finite. The remaining incidence terms are O(s^(4/3)n^(4/3)+s²+n²). Substituting the sharper Jensen bound 4M²/s shows

    M² ≤ O_ε(s² n^(7/4+2ε) + s^(7/3) n^(4/3) + s³ + sn² + sM).

Taking the positive quadratic root gives the claimed unbalanced bound. For s<2 the count is zero.

M. Sharir and J. Zahl, “Cutting Algebraic Curves into Pseudo-segments and Applications,” Theorem 1.3 and §3.2, Journal of Combinatorial Theory, Series A 150 (2017), 1–35. https://arxiv.org/pdf/1604.07877

Mpouralntinio's public Erdős 104 team note #996059, December 2, 2026 at 16:01 UTC, flags a proposed 15/8+ε bound for two contacts on one supporting **circle** as informal, due to a missing uniform unbalanced estimate. Note #1000538, at 16:49 UTC, records a 35/18 upper bound for two bounded-degree supports conditional on its stated preprint and extraction inputs, an earlier branch-value recovery argument, and a remaining family-degree issue for the 15/8+ε route. The argument here establishes the **line** theorem directly by a four-parameter family of explicit two-walk correspondences and handles the coincident projections algebraically. A supporting circle requires its own equations and multiplicity proof. https://www.lefttosolve.com/p/erdos-104
