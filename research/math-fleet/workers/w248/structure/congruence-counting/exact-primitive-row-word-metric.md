# Exact reconstruction of the integral word metric and all signed congruence balls from primitive rows

Use the physical letters S=(0,−1;1,0), −S, T=(1,1;0,1), T⁻¹. Write Γ=PSL₂(ℤ) with letters s,t,t⁻¹, length L, and P=⟨t⟩. For a primitive integral row v up to global sign let ρ(v) be its marked row distance from (0,1). Let M have top row u and bottom row v. Let π(M)∈{0,1} be the parity of the permutation of the three nonzero binary row vectors induced by M modulo 2.

The integral projective word length is the **least integer of parity π(M)** at least

    max(ρ(v), ρ(u)−1).

Thus it differs from this integer lower bound by just zero or one, for every integral unimodular matrix, however large. The two row distances are computed independently. Conversely all integral determinant-one pairs of rows satisfying these tests give exactly the marked ball, without a search over matrix words. At any modulus n the original projective word length is the minimum of this expression, with its parity correction, over the determinant-one integral lifts of the given residue.

There is also a direct formula for the **original signed** groups. Each primitive signed integral bottom row v has exactly one shortest integral completion G_v under left translation by Tᵏ. The other completions have physical lengths w(v)+|k| at TᵏG_v. Here w(v)=ρ([v]) except w(0,−1)=2. At level n fix an actual matrix g₀ over each primitive residue row v₀ and define τ(v) modulo n by G_v≡T^{τ(v)}g₀ for every primitive integral v≡v₀. Then at every level n≥2,

    d_signed(Tᵗg₀) = min_{v primitive, v≡v₀ mod n} [ w(v)+|t−τ(v)|ₙ ].

Equivalently the true ball on that physical cyclic fiber is the union of the phase intervals of radii R−w(v) centered at τ(v), using just the lifts with w(v)≤R. The interval lengths, wraparound, overlaps and the exceptional negative integral identity all belong to the signed formula.

## The edges at the two central hexagons

Use the usual tree of hexagons of Γ: a face is a marked relation (st)^3, neighboring faces share an s-edge, and the dual is a tree. This follows from the Cayley presentation Γ=C₂*C₃; it is also the model proved in bilateral-product-neighborhoods.md. The two faces incident with {1,s} have four exterior s-edges, represented by {t,ts}, {t⁻¹,t⁻¹s}, {st,sts}, {st⁻¹,st⁻¹s}. Distances in these two faces can be read internally because any excursion across an exterior s-edge can be replaced by a path of length at most one between its endpoints.

The t-line P enters two of those four exterior branches, through t and t⁻¹. Its left translate sP enters the other two through st and st⁻¹. Each t-line follows a simple chain of faces: consecutive t-edges cross the shared s-edge at their common vertex and do not immediately return. A tree then precludes a repeated face. For a core vertex, distances to either line can be minimized at core vertices of that line. Indeed from the far endpoint tʲs of a line separator {tʲ,tʲs}, its distance to tᵏ is 1+|k−j|. To verify this last equality, expand stᵐ in C₂*C₃. It has at least 2|m|−1 syllables, and its marked length has the parity of 1+|m| because both marks reduce to transpositions modulo 2. The obvious spelling attains 1+|m|. The same argument translates to sP.

The finite distance table (both sign choices in each row) is

| Vertex | Distance to 1 | Distance to P | Distance to sP |
| --- | ---: | ---: | ---: |
| 1 | 0 | 0 | 1 |
| s | 1 | 1 | 0 |
| t^{±1} | 1 | 0 | 2 |
| t^{±1}s | 2 | 1 | 2 |
| st^{±1} | 2 | 2 | 0 |
| st^{±1}s | 3 | 2 | 1 |

For a g in a component attached along {t^{±1},t^{±1}s}, every path to 1 or to sP passes through that two-point separator. At both endpoints the distance to sP is at least the distance to 1, so d(g,sP)≥L(g). At the endpoints of either of the other separators d(w,P)≥L(w)−1; all paths from that branch to P or 1 must cross its separator. Hence d(g,P)≥L(g)−1 there. The table also checks the core itself. This proves

    max(d(g,P), d(g,sP)−1) ≤ L(g) ≤ max(d(g,P)+1, d(g,sP)).

The lower bound is the triangle inequality since 1∈P, s∈sP. The interval consists of two consecutive integers. The coset distances are ρ(v),ρ(u), respectively, by the bottom-row and signed top-row tests. The parity homomorphism therefore gives the stated exact answer.

## The whole integral translation line has a unique closest point

For every g there is a unique integer j with

    d(g,tᵏ)=d(g,tʲ)+|k−j| for all k∈ℤ.

In the dual tree consider the corridor of all faces traversed by P. A vertex belongs to a corridor face or lies in an attached component separated by its third s-edge from one corridor face. Let [tⁱ,tⁱ⁺¹] be the line segment in that face. A path to a line point on the left must cross {tⁱ,tⁱs}, and on the right it must cross the corresponding separator at i+1; at the junction vertices the formula is immediate. From either endpoint of a separator, the formula |stᵐ|=1+|m| proves the shortest route to a line point on the far side can go via its actual axis endpoint. Hence distances along the two half-lines decrease to d(g,tⁱ) and d(g,tⁱ⁺¹) and then increase at slope one. Those two middle distances differ by exactly one, by adjacency and parity. Their smaller endpoint is the unique required j. This proves the V-shaped profile on every complete integral translation orbit.

Left translating a closest point back to the identity yields a unique length-minimizing matrix in each projective bottom-row fiber, since two integral completions with the same signed bottom row differ by exactly one Tᵏ. The generating series of integral primitive projective row distances follows at once. The group series is (1+z)(1+z+z²)/(1−z−z²); divide by the line series (1+z)/(1−z) to obtain **(1−z³)/(1−z−z²)**. In particular the row ball at radius r≥1 has exactly 2F_{r+1} points, with F₁=F₂=1.

For a signed bottom row not equal to (0,±1), all projected completions require a rotation. A shortest word therefore lifts with either central sign by changing that rotation sign, and the entire same V-profile transfers. At (0,1) the matrices are Tᵏ, with shortest length |k|. At (0,−1) they are −Tᵏ, with lengths |k|+2: a word of length |k| containing a rotation has fewer than the 2|k| reduced syllables of Tᵏ, a rotation-free word cannot give the negative lift, parity excludes |k|+1, and S²Tᵏ attains the bound. The argument at k=0 is immediate. To obtain the finite signed formula, lift an actual shortest word integrally in one direction. In the other direction choose a shortest integer displacement in the phase residue class and reduce the corresponding integral completion. These are exact inequalities in both directions for the registered letters.

## An exact counting relation and a one-sided bound for adjacent original ranks

For radius j on each signed bottom-row circle, dilate the reached phases by one in both directions. Let Eⱼ count, over all circles, the number of newly reached positions under this horizontal dilation alone. Let bⱼ₊₁ count new seed positions at weight j+1 still outside the dilation. The interval formula gives gⱼ₊₁=Eⱼ+bⱼ₊₁ exactly. The uncovered gaps of lengths 1,2,3 in the radius-(j−1) balls have total weighted count Aⱼ₋₁ with weights 1,2,1. Empty and full circles contribute zero. Then

    bⱼ₊₁−2bⱼ−Aⱼ₋₁ ≤ gⱼ₊₁−gⱼ ≤ bⱼ₊₁+bⱼ−Aⱼ₋₁.

Indeed a covered, nonfull circle with a gap of length k contributes min(2,k) to horizontal growth. Ordinary dilation changes this to min(2,max(0,k−2)), with difference exactly the stated three weights. Adding one new seed to a dilated ball changes its exterior count by at least −1 and at most 2, also on initially empty or full circles. Apply this to all bⱼ seeds. In particular the ranks cannot increase on a step having bⱼ+bⱼ₊₁≤Aⱼ₋₁. This reduction replaces the signed adjacent-rank question by a comparison of explicit arithmetic births and closing one-dimensional gaps. Bounds for all middle and late births are not proved here.

verify-integral-row-metric.cjs independently constructs every primitive row through radius 22 and finds every determinant-one pair through predicted radius 21 using Bézout completions. It checks the predicted length of each full matrix against an independent breadth-first search in Γ and confirms no missing matrices. The inputs have 57,314 projective rows, largest row entry 631, and 150,044 distinct matrices. Exactly 57,310 of those matrices require the one-step parity correction.
