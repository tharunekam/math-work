# A penultimate observer cannot skip a two-neighbor diameter corner

Let A,B,C be successive vertices of the convex polygon of primary diameter endpoints, and let V be a common diameter mate of A and B. Suppose VC≤L and AC≤√2 L, where D>L are the top two lengths. If u is a non-diameter endpoint, uA=uC=L and uB≤L are impossible.

Scale L to one and put u at the origin. Rotate so that A=(c,s) and C=(c,−s), where c²+s²=1 and c≥s>0. The inequality c≥s follows from the stipulated bound on AC. The chord AC separates the ear B from every other old hull vertex, including V.

First u lies on the V side of AC. Otherwise V is in the unit disk cap x≥c, since uV≤1. For every (v,w) in that cap, |(v,w)−A|≤AC, with equality only at C. Indeed w≥−s, and v²+w²≤1 gives |(v,w)−A|²≤2−2(cv+sw)≤4s². Equality forces v=c and w=−s. But VA=D≥AC and V≠C, a contradiction.

Thus B=(b,t) has b>c and b²+t²≤1. Set p=b−c>0 and q=s−t>0. The unit-disk inequality gives cp≤sq, hence p≤q because c≥s. Write V=(v,w). From VA²>1≥VC² one gets w<0. The equality VA²=VB² gives 2vp−2wq=b²+t²−1≤0. Hence v<0 and, since p≤q, vq≤vp≤wq. Thus v≤w<0. Finally

    VC²−1 = v²+w²−2cv+2sw
           ≥ v²+w²+2(s−c)v > 0,

contradicting VC≤1. This proves the claim.

For the bare eleven-cycle, every successive triple has a common mate for A,B, and that mate has exactly two diameter neighbors, so VC≤L. The chord AC has cyclic step two and is below D, so AC≤L. Thus this application holds for every gap between the highest two lengths. Therefore a two-contact outsider cannot skip an inactive intermediate old vertex. All such outsiders connect adjacent old vertices. The earlier interval bound already limits a two-contact pair to cyclic separation at most two, so this removes every remaining skipped pair. This proof is independent of the finite graph census.

The same cap argument also rules out three consecutive penultimate contacts when their common diameter mate has only two neighbors. If all three share one diameter mate, the unequal-radius circle intersection bound rules out three contacts directly. These observations give the two-contact conclusion for the path and cycle-plus-leaf diagrams independently of the earlier diameter-ratio proof.
