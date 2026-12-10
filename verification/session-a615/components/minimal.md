# Smallest-component proof without enumeration

Erdős 64, incidence order 35. Session sess-20261210-0059-a615.
This replaces the finite quotient diagnostic in derivation.md with local identities.
It does not assert that simultaneous connectedness is impossible.

Assume there is no distance component of size five on either side, but
some distance graph is disconnected. Choose a component A of minimum size
across the two colors, interchanging colors if necessary. Put a=|A|;
6 ≤ a ≤ 17. Write u for its indicator, t=Bᵀu and s=Cu.

Since DB=BD' and Du=4u, we have D't=4t. Thus t is constant on each
line component, by the maximum principle for a four-regular graph.
Likewise s is constant on each point component as C commutes with D.
We do not need equality of the number of components on both sides.
Write d for the value of s on A. Directly from C²u=Ju+u,
the regularities and BBᵀ=C+3I, one has

    ∑ t = 3a,    ∑ t(t−1) = ad,
    ∑ s = 6a,    ∑ s² = a(a+1),    s = Bt−3u.

Each nonempty level set of t has size at least a. Value three is impossible:
it would use the entire incidence budget, giving d=6, s=0 outside and
a(a+1)=36a, hence a=35. If only value one is positive, then d=0;
Cauchy on the complement gives 36a² ≤ (35−a)a(a+1), i.e.
(a−5)(a+7) ≤ 0, impossible. There are just two remaining patterns.

### Both one and two occur

The one and two fibers L₁,L₂ have exactly a lines each, each a single
component, and d=2. Apply the same level-set argument to each Lᵢ,
now looking at the counts of lines in Lᵢ through each point.
For L₁ the count on A is one, and for L₂ it is two, by double counting
and constancy on A. Moreover each of the a points of A has exactly
one incident line in L₁ and two in L₂.

For L₁, the one level set already contains A. Could the distribution
be all ones? No: the preceding Cauchy contradiction applies with
the colors swapped. Hence outside A there is exactly one component P
of size a whose points each lie on two L₁ lines, with zero elsewhere.
For L₂ the count on A is two. There are a incidences left, so they
are all in a single component Q of size a, contributing one each.
Outside A we therefore have s=2·1_P + 2·1_Q.

If P=Q then a(a+1) = 4a+16a, forcing a=19. Otherwise a(a+1)=4a+8a,
forcing a=11. But the three components A,P,Q then leave two points,
too few for any remaining component. Both alternatives are impossible.

### Only two occurs

The two fiber L has size 3a/2, and d=3. Outside A every s is even,
with ∑s=3a and ∑s²=a(a−8). Thus a(a−8) ≥ 6a, giving a≥14.
The complement of L is nonempty since a≤17 and must contain at least a
lines. Therefore 5a/2≤35, forcing a=14 and |L|=21. Equality of the
second-moment bound shows that all outside values are 0 or 2;
since their sum is 42 on 21 points they are all 2.

Each of the 21 outside points consequently lies on exactly one L line
and each of those lines contains precisely one outside point. Identify
these coordinates. With the complement of L first on the line side,

    B = [ 0   F  ]
        [ Hᵀ  I  ].

Both F,H have row sums three and column sums two. The 14 and 21 parts
have no distance edge between them on either color. The off-blocks
of C² and C'² therefore equal the rectangular all-ones matrix. The
matrix obstruction in ClassifierComponentObstruction.lean applies after
the Gram computation from derivation.md.

Conclusion: if the two distance graphs have no five-clique then BOTH
are connected. This reduces the missing clique implication to a
connected-case theorem. The counting proof above is mathematical;
it becomes formal evidence only as its individual lemmas pass Lean.
