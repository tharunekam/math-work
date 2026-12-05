# White center runs and the black population of their starting row

Let W(a) count the black sites in row a of Rule 30 started from a single black cell.
A white center run of n consecutive times starting at a satisfies

    17 n + 4 W(a) ≤ 17 a + 48.

Thus any hypothetical sequence of white runs with n/a approaching 1 would require W(a)/a to approach zero along their starting ages. The argument proves a quantitative coupling between these two unresolved asymptotic observables. It gives no positive linear lower bound for W(a) or proof of the prize statement.

Let d be the distance from the origin to the first black cell on the right in row a (a nonempty white run forces 1≤d≤a). Condrey’s finite zero-trace profile, already checked in WhiteProfile, prescribes row bits at sites −m, 0≤m<n. Only m=d and odd m>d are black. The laboratories' odd checkerboard therefore holds on the open interval −n<z<−d.

Four consecutive alternating outputs force the leftmost predecessor, as in Jean-Pierre Goux and Claude's sponsor submission R30-20261025-0554f7. Repeating this local fact t times gives the same checkerboard at age a−t on −n−t<z<−d−4t. When a≥d+2 take t=floor((a−d−2)/5), so d+2≤a−5t≤d+6. If a<n+2t, the two adjacent always-black left-edge sites z=−(a−t) and z+1 would both be in this alternating interval. Consequently 5n≤3a+2d+12. For a<d+2 the established single-seed n≤a suffices.

When d<n, at most one plus floor((n−d)/2) left sites are black among indices 0≤m<n. There are at most a−n+1 further black sites on the left and a−d+1 on the right. Thus 2W(a)≤4a−3d−n+6. Add twice this last inequality to three times the bound on 5n, then rearrange. For d≥n use W(a)≤2(a−n)+2 and n≤a. The zero-length case uses only the light cone.

The current Lean entry is the new theorem in ExactWhitePopulation plus independently named geometry and counting lemmas. The workflow audits the source against the exact orbit definitions from FormalConjectures and validates each standard axiom list. No individual checker pass or root result is claimed before a corresponding receipt.
