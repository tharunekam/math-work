# The dense subcap has at most four missing pairs in every remaining layout

This holds in all three possible layouts for (13,0,21,5). Write f=6+r for the number of completely signed two-maximum planes, with r=0,1,2. All ten pairs of maxima are joined on ten distinct planes. Write g for omitted maximum–heavy pairs, b for the total number of light incidences on planes with no maximum, and j for the number of two-maximum planes carrying two heavies. Each of the other 10−f−j pair planes carries one light and one heavy.

Among the 65 possible maximum–light pairs, exactly 55+g are joined, since the five maxima omit ten nonpivot neighbours altogether and all ten maximum pairs are joined. Counting by the lights' planes gives the same number as 39−b+2f+(10−f−j). Thus

    g+b+j=r.

Let u count joined light–light pairs in addition to the f forced by the completely signed pair planes. The 26 dense marks are the five maxima and 21 heavies. They have 747 neighbour incidences altogether. The lights have 117, of which 2(f+u) are with other lights. Therefore (747−117+2(f+u))/2=315+f+u dense pairs are joined. If δ counts the missing dense pairs, then

    δ = 10−f−u = 4−r−u,        missing heavy–heavy pairs = δ−g.

Every heavy sees precisely two more lights than its total number of missed heavy and maximum neighbours.

There are 40 one-maximum planes and 22 zero-maximum planes. Let s₃ count one-maximum planes with three lights. At most two light incidences occur on zero-maximum planes, so no such plane has three lights. If a host has l lights, the indicator that it has none equals 1−l+binom(l,2)−binom(l,3), since l≤3 on all hosts. Summing yields exactly 72−39+(f+u)−s₃=43−δ−s₃ host quadrangles supported entirely on the dense subcap. The file dense-budget-profiles.json gives all 7, 13 and 16 numerical type profiles at r=0,1,2 respectively. Passing the identities alone does not imply physical realizability.

## Sections of the whole rank-seven family

A coplanar four-set of dense marks that is not its own host forces one missing edge in each of the three pairings of its vertices. Otherwise the two joined secants meet in an ordinary point, forcing their two host planes to coincide. Two different four-caps can share at most two marks, since three span their plane and a plane over F₃ has cap size at most four. Thus two different nonhost four-caps would require at least five missing edges. At most one exists when f=6 or 7. When f=8 every coplanar four-set of dense marks is an actual host.

At f=8, every projective solid has at most five dense marks. If it already contains a dense host and two further dense marks a,b, their line meets the host at an ordinary point o, so ab is missing. The point o is on a secant of the host's four-cap, giving a second dense four-cap with a,b. This would have to be an actual host, which is impossible: two different projective planes in a solid share a line. If the solid contains no dense host, then every four of its dense marks are independent. Six such marks cannot occur in a rank-four ternary flat. The two-dimensional kernel of the corresponding four-by-six matrix would have six pairwise projectively distinct nonzero coordinate columns. There are only four points in PG(1,3).

At f=8 every hyperplane has at most seventeen dense marks. If H contains a dense host plane P, each of the remaining dense marks in H uses a distinct quotient direction in H/P by the five-point solid bound. There are thirteen directions. If H contains no dense host and has n dense marks, at least binom(n,2)−2 dense pairs are joined in H. Any noncontained nonpivot host supplies at most one such pair; a contained host supplies at most three. There are 72 nonpivot hosts and at most seventeen of them inside H, so binom(n,2)−2≤72+34, giving n≤15 in this case. The same arguments hold whenever δ≤2, regardless of the value of f.

These conclusions reuse the section arguments originally established for six full pair planes in dense-heavy/DENSE-SECTION-BOUNDS.md. The new global degree accounts are exactly what extends the small-defect conclusions to eight full pairs. The weight-five extreme-section profiles for the heavy-only code use additional properties of the six-pair case and are not assumed here.

Run `node verify-dense-budget.mjs` to enumerate the profiles and check the identities.
