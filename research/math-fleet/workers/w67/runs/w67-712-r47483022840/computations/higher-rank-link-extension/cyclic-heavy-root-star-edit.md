# Simultaneous heavy-root star edits strictly improve the cyclic density for every k>r>=5

W67 generation 7, independent lower-construction strand. This is a constructive improvement over the kernel-verified Sidorenko cyclic bound, not an exact value of the registered root or a claim of priority over the literature.

Put m=r-1>=4 and q=k-1>=m+1. Use q cyclic fibres of size L, with colours modulo q. The old missing r-sets are exactly those with a start j such that every prefix of s colours, 1<=s<=m, contains at least s+1 of their vertices. The old present r-sets form the Sidorenko cyclic construction.

## Simultaneous modifications

For EVERY colour j, insert all r-sets consisting of m vertices of fibre j and one vertex of fibre j+d, for d=1,...,m-2. Delete all r-sets consisting of m vertices of fibre j and one vertex of fibre j+m. These are physical edges, not labelled words; the heavy root is unique since m>=4.

The inserted sets were missing: prefixes of length <=m-1 already contain m vertices, and the entire m-window contains m+1. The deleted sets were present: the only possible missing start would be j (the other occupied colour has just one vertex), but the m-window at j contains only m vertices. All insertion and deletion families are disjoint.

## All-rank clique obstruction

Let T be ANY k-set, and write c_i for its cyclic fibre counts. The increments c_i-1 have sum +1. Choose a cyclic cut j whose every nonempty prefix has strictly positive sum. Such a cut exists by choosing the last minimum of the cumulative heights at indices 0,...,q-1: before wrapping later heights are strictly greater, and after wrapping the +1 total gives strict positivity even at an earlier equal minimum.

In particular the first s colours from j have at least s+1 vertices of T for every 1<=s<=q. Select the first r vertices of T in colour order from the first m colours (arbitrary order within a fibre). There are at least r such vertices. The selected edge E satisfies all strict missing prefixes, since truncating counts to the first r vertices cannot reduce a prefix below s+1<=r.

If E is not an inserted edge, it remains missing and T cannot be a clique. Otherwise its heavy root must be j: the first prefix contains at least two vertices, whereas the singleton cannot be a start. Thus E consists of m vertices S in j and a singleton x in j+d with 1<=d<=m-2.

Case 1: T contains an additional vertex y in the first m colours at j. If y lies in j, then S union {y} is an all-one-colour missing edge, never inserted. Otherwise take any z in S and form F=(S minus {z}) union {x,y}. For every prefix of length s<=m-2 there are m-1>=s+1 vertices in j alone. The prefix of length m-1 contains those m-1 and x, since d<=m-2. The full m-window contains all r vertices. Hence F was missing. It has m-1 vertices in j and at most two in any other fibre; since m>=4, it has no heavy root of size m and was not inserted. This F remains missing.

Case 2: T has no extra vertex in the first m colours. Those colours contain exactly the r=m+1 vertices of E. By positivity of the prefix of length m+1 (which exists since q>=m+1), the next fibre j+m contains at least one vertex y of T. Then S union {y} is an explicitly deleted edge.

Every T contains a missing edge after the edits, so the edited construction is K_k^r-free for all k>r>=5. In particular the proof handles arbitrary simultaneous insertions at all roots: it does not merely destroy private witnesses of individual inserted edges.

## Exact finite and asymptotic gain

For balanced fibres, the number of added edges is q(m-2) choose(L,m)L, and deleted edges number q choose(L,m)L. The gain is therefore exactly q(m-3) choose(L,m)L, positive for L>=m. Dividing by choose(qL,r) and taking L to infinity gives
    gain = r(m-3)/q^m = r(r-4)/(k-1)^(r-1).
Since the old construction has limiting missing density (m/q)^m, the new construction proves
    d(k,r) >= 1 - ((r-1)^(r-1) - r(r-4))/(k-1)^(r-1),   k>r>=5.
For example d(10,6)>=55936/59049, strictly improving the previous cyclic bound 55924/59049 by 12/59049. For (k,r)=(6,5), the bound is 374/625, versus 369/625. This is a genuine improvement of the stronger cyclic model, not just the much weaker earlier repeated-fibre construction. Other published constructions may be stronger; no claim of literature-optimality is made. The proof also works when m=3, because the alternative missing edge has at most two vertices in each fibre, but the balanced gain is zero there. We state and test the strict-gain range r>=5.

## Executed replay

The companion JS exhausts all k-occupancies for ranks 5..8 and k=r+1,...,min(r+4,11), independently searches suboccupancies for a remaining missing edge, checks the unique positive cut and the explicit obstruction, and checks exact binomial edit counts for six clone sizes. The finite regression is mathematical corroboration, not an official Lean proof. Root IN_PROGRESS.
