# A third-order correction when the uniformity is one modulo six

Let r≥7 have r≡1 mod 6 and let m=r+3. On an m-set Q in a simplex-free r-graph, write bᵢⱼ for the number of present edges in Q minus i and j. Each bᵢⱼ is at most r. The symmetric deficiencies dᵢⱼ=r−bᵢⱼ are integers between zero and r. Equivalently, the missing complementary triples cover each pair and dᵢⱼ is its excess covering multiplicity. For each i write Dᵢ=Σⱼdᵢⱼ. If eᵢ is the number of present edges in Q minus i then 2eᵢ+Dᵢ=r(r+2). Each Dᵢ is odd. Also Σᵢeᵢ=3e(Q).

Put w(d)=d(r+1−d). Every positive term is at least r, with equality only at d=1,r. An interior entry 2≤d≤r−1 costs at least 2r−2. If it is the sole positive entry of its row, it must be odd, so 3≤d≤r−2 and its cost is at least 3r−6. With any other positive entry the row costs at least 3r−2. An interior entry affects two distinct rows. Their combined excess over two baseline row costs r is at least 4(r−3)≥2r. Every other row costs at least r.

If all entries are 0,1,r, every row has an odd positive number of nonzeros. A row with at least three entries contributes an excess of at least 2r. If each row had exactly one nonzero, then all Dᵢ would be 1 mod 3. The row identity would give eᵢ≡1 mod 3 at every vertex. But Σeᵢ=3e(Q) and m=r+3≡1 mod 3. This excludes the last possibility. Upon dividing the total row sum by two we obtain

    Σ_{i<j} w(dᵢⱼ) ≥ r(m+2)/2.

The right side exceeds the earlier averaged two-layer bound by r. Let S be the sum over all (r+1)-sets of b(r−b), with b their edge count. Sampling Q, and using Σ_{i<j}dᵢⱼ=r choose(m,2)−3e(Q), yields for every n≥r+3

    S/choose(n,r+1) ≥ (r+1)p − r(r+1)/(r+2) + 2r/((r+3)(r+2)),

where p=e/choose(n,r). The adjacent-degrees second moment gives, on passing to a registered limiting density d,

    r(r+2)d² ≤ (r+2)(r−2)d + r − 2r/((r+3)(r+1)).

The same row argument gives a discrete gap in every odd rank r≥7: the bound Σ w ≥ r(m+2)/2 holds unless the positive pair support is a perfect matching with weights only 1 and r. The congruence hypothesis rules out this exception. These inequalities are auxiliary upper bounds; the exact density remains open. The arithmetic and arithmetic-to-physical bridges require pinned Lean verification.

## Equality witnesses and the finite extremal number

Write r=6t+1, m=6t+4, q=2t+1. Start with the Bose Steiner triple system on Z/q × Z/3. Its vertical triples take all three levels of a fixed first coordinate. For distinct first coordinates x,y and level i, add {(x,i),(y,i),((x+y)/2,i+1)}. Division by two is multiplication by t+1 modulo q. A same-level pair determines its block. For a pair from consecutive levels, equal first coordinates give a vertical block, while different first coordinates determine the second base coordinate by y=2z−x. Hence every old pair occurs exactly once.

Add one new vertex to the 6t+3 old points. Choose a path of two edges on old vertices 0,1,2, centred at 0, and match the remaining old vertices in pairs. Adjoin the new vertex to each of these old pairs. Every old pair now has multiplicity one or two. There are m/2+1 doubled pairs, with degree three at the path centre and degree one everywhere else. Thus the score is exactly r(m+2)/2. The blocks are interpreted as missing complementary triples. The complementary r-graph is simplex-free.

The construction also attains the exact finite value ex(m,K⁽ʳ⁾_{r+1}) = choose(m,3) − (m²+2)/6. Each vertex in a covering by missing triples lies in at least m/2 blocks. Consequently 6 times the number of blocks is at least m². Since m²≡4 mod 6, it is at least m²+2. The construction uses (m−1)(m−2)/6 + m/2 = (m²+2)/6 blocks. This finite covering number is classical. Fort and Hedlund, *Minimal coverings of pairs by triples,* Pacific Journal of Mathematics 8 (1958), 709–719, https://msp.org/pjm/1958/8-4/pjm-v8-n4-p08-p.pdf . Its role here is to witness equality in the strengthened local boundary inequality. The exact integer replay checks all pair multiplicities and the objective in ranks 7,13,…,151.
