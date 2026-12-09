# A short distance from two penultimate contacts

In the nineteen-site one-rare, nine-distance case with bare eleven-cycle diameter graph, write D for the diameter and L for the penultimate length. The half-lens theorem excludes every penultimate edge between outsiders because such an edge would make the diameter graph bipartite. The complete argument is recorded in penultimate-half-lens.md at commit 2fb43d5d31a585d85e3428f326589ee0d7ee5ee5. There are eight outsiders. At most eleven old pairs have length L, so twenty L-pairs force an outsider u with at least two L-contacts. The five-site and circle-cap arguments bound the contact count by two and place those two contacts at consecutive old vertices A,B. Every consecutive pair on the bare eleven-cycle has a common diameter mate V.

Put s=AB≤L, h=√(L²−s²/4), and k=√(D²−s²/4). The opposite-side placement of u and V gives uV=h+k>√3 L>L, contradicting the outsider distance bound. Therefore uV=t=k−h>0. Since h≥√3 L/2 and k>√3 D/2,

    t=(D−L)(D+L)/(h+k)<2(D−L)/√3<7(D−L)/6.

The minimum global distance d₁ is at most t. Thus 7(D−L)−6d₁>0.

The eleven-cycle has an induced matching of three diameter edges. The established diameter-direction bound gives 3D²≤4L². With Δ=D²−L², the circle equations imply 9k²≤13h². Consequently 99k<119h, since 119²−13·99²/9=4. Multiplying 109(k−h)<10(k+h) by k−h gives

    109d₁²≤109t²<10Δ.

In ordinary length gaps the first row is [-6,0,0,0,0,0,0,0,7]. In squared-length gaps the second is [-109,0,0,0,0,0,0,0,10]. Both inequalities are strict. The endpoint solver applies them to the bare eleven-cycle and the two surviving ten-endpoint diagrams. Existing callers of the general convex-cone routine receive empty additional row lists.

CommonMateGap.lean contains three scalar lemmas with explicit hypotheses and no proof holes. Its native checker is pending. The geometric reduction and cone integration are ordinary reasoning pending the complete Lean assembly. Independent review of both inequalities was supplied by the primary-endpoint worker before integration.

## The two ten-endpoint diagrams

For the path diagram 194 and the nine-cycle with a pendant 198, work in the already established sector with no penultimate edge between outsiders. Each outsider has at most two penultimate contacts. Every old endpoint is active, so the cyclic-interval theorem makes a two-contact mask an actual adjacent pair. At most nine old pairs have length L. The twenty-pair lower bound and the nine outsiders force a two-contact outsider.

Every adjacent pair in diagram 198 has a common diameter mate. For diagram 194 the only exceptions are {0,1} and {5,6}. The complete remaining contact catalogue contains 34549 profiles, and every one contains a two-contact mask among {6,12,24,48,192,384,513,768}, each having a common mate. The exhaustive audit retains all old chord masks, including the full mask. Both diameter diagrams have an induced matching of size three, giving the same squared-radius bound. The two gap rows therefore apply throughout both retained ten-endpoint sectors. The catalogue audit and its immutable input reference are recorded in primary-ten-common-mate-audit.json.
