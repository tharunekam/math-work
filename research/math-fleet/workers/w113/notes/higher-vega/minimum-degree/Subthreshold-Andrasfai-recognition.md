# Near-extremal Andrásfai images already map to the five-cycle at minimum degree 8/25

Let \(F\) be any finite triangle-free graph homomorphic to an Andrásfai graph. Give it a probability weighting of positive support. If
\[
        \delta(F)\ge8/25,\qquad \beta(F)\ge 1/50-1/80000 ,
\]
then \(F\) maps to the five-cycle. The conclusion uses the original fractional half cost and the minimum neighbourhood mass; it allows unused sites and arbitrary missing allowed pairs.

Complete the image to a weighted Andrásfai graph \(H\) with ordered density \(\rho\), independence ratio \(\alpha\), and minimum degree at least \(8/25\). All weights below are in units of total original mass. Set \(\theta=1/80000\). As in [the interval argument](Five-cycle-stability.md),
\[
             \rho\ge2/5-11\theta,\qquad \alpha\le2/5+7\theta.
\]
Delete from \(H\) all rows of degree at most \(17/50\), of mass \(t\le306\theta<1/250\); this uses mean deficiency \(\alpha-\rho\le18\theta\) and \(\alpha-17/50>1/17\). The remaining set \(S\) with mass rescaled to one has minimum degree greater than \(1/3\), since \(t<1/100\). Its independence ratio is at most \(\alpha/(1-t)<17/42\). Its ordered density is at least \((\rho-(17/25)t)/(1-t)^2\ge\rho>347/882\); for the middle inequality use \(\rho(2-t)\ge17/25\).

Map \(H[S]\) surjectively to its least possible Andrásfai index and complete its image. The completion retains these strict degree, density and independence inequalities in the needed directions. At every index \(i\ge3\), the [cyclic slack calculation](Five-cycle-stability.md) shows that either \(\alpha\ge17/42\), or \(\rho\le347/882\). Thus \(S\) has a five-cycle map. A bipartite image is also covered by this assertion.

For the five classes on \(S\), let \(d_i\) be the sum of the two classes adjacent to label \(i\), in original units. These pairs are independent in \(H\), so \(d_i\le\alpha\) and \(\sum d_i=2(1-t)\). It follows from \(w_i=1-t-d_{i-2}-d_{i+2}\) that
\[
                   w_i\le3\alpha-(1-t)\le1/5+t+21\theta<205/1000=:A .
\]
The total missing **unordered** edge mass between consecutive pairs on \(S\) is at most
\[
     D=\frac{(1-t)\alpha-\rho+(17/25)t}{2}
          \le9\theta+(7/50)t<13/20000 .
\]
Indeed, the allowed ordered mass is at most \((1-t)\alpha\), and deleting all low-degree vertices removed at most \((17/25)t\) of ordered mass. An upper bound \(D\) obtained by this formula is nonnegative since it dominates an actual missing mass.

Every vertex of \(H\) has more than \(316/1000\) of its neighbours in \(S\). Call a class large at that vertex if it has more than \(26/1000\) of its neighbours. Two consecutive classes cannot be large because \((26/1000)^2>D\). If at most one class is large, the total is bounded by \(A+4(26/1000)<316/1000\). There are exactly two large nonconsecutive classes. Each initially has more than \(316/1000-A-3(26/1000)=33/1000\) of the neighbourhood. Each of the other three classes is adjacent to a large class in the five-cycle. The missing edge products show that the combined neighbour mass in those three is less than \(D/(33/1000)\). Substituting this estimate once gives more than \(9/100\) in each large class. Substituting it a second time gives more than \(316/1000-A-D/(9/100)>A/2\). Two vertices sharing a large class have a common neighbour. The unique label between the two large classes yields a five-cycle map on all of \(H\), hence on \(F\).

## Restoring sparse deleted edges

Suppose now \(F\subseteq G\), \(G\) is triangle-free, \(F\) is five-cycle-mappable and \(\beta(F)\ge1/50-\theta\) for any \(0<\theta\le1/80000\). If \(\delta(G)\ge3/10+206\theta\), then \(G\) also maps to the five-cycle. The ten-half argument on \(F\) gives class imbalance at most \(20\theta\) and missing mass in \(G\) at most \(11\theta\). Mark classes holding more than \(\sqrt{11\theta}\) neighbours of a vertex. Exactly two are marked as in the [one-sided edit lemma](One-sided-edit-neighbourhood.md), and each has mass at least \(1/10-20\theta-3\sqrt{11\theta}>1/16\). Missing products then bound the other three classes together by less than \(176\theta\), or zero if unoccupied. The two marked neighbour sets each have more than half their full class mass, since \(206\theta=(3/2)(20\theta)+176\theta\). Assign the common intermediate cycle label as before. At \(\theta=0\) all five classes of \(F\) are balanced and completely joined, so its spanning triangle-free supergraph has no further allowed edges.

## Uniform cyclic full-column gap of 1/100000

Return to the [cyclic recognition proof](endpoint/Cyclic-five-cycle-recognition.md) with \(\varepsilon\le1/100000\). We give the stronger constants without appealing to min-degree rigidity at \(1/3\) for the graph after the edits.

The heavy-column cap \(399/20000\) and the \(u\ge1/3\) pair selectors still exclude those cases. For \(49/200\le u\le1/3\), the exterior-base mixture uses \(\lambda<1/10\), \(o<1/3\). Its upper bound increases from \(H(u)\) by at most \(7\varepsilon(\lambda(1-\lambda)o+\lambda^2/2)<(27/100)\varepsilon\); the original gap \(>1/70000\) exceeds \(1.27\varepsilon\). On \([1/16,49/200]\) convexity gives \(I(u)\le\max(I(1/16),I(49/200))<1/50-2/100000\), whereas the actual density correction costs less than \(\varepsilon\). On \([0,1/16]\), \(I(u)=(2/5-u/15)^2/8\le1/50-u/152\); thus \(u\le304\varepsilon\). The relaxed interval bound \((\rho^2+u^2/3)/8\) gives \(\rho>39/100\), so \(u<\rho-1/3\) and the true terminal correction vanishes. An unambiguous seam has no correction in the first place. It follows that the total full mass is at most \(270\varepsilon\) as in the original argument.

Delete the cheapest adjacent site pair in each full column. The resulting spanning graph \(F\) maps to an Andrásfai graph, and its total removed mass is at most \(2025\varepsilon^2\). Each physical vertex loses at most the mass of one opposite endpoint site in its own column, at most half of the total full mass. Therefore
\[
        \delta(F)\ge1/3-135\varepsilon>8/25,\qquad
        \beta(F)\ge1/50-\varepsilon-2025\varepsilon^2>1/50-1/80000 .
\]
The two parts of this paper first map \(F\), then the original graph, to the five-cycle. Any positive full column is now excluded by the elementary six-step walk and its three physical external opposite-pair neighbours. Consequently **every** closed-degree cyclic graph with a positive full column has \(\beta<1/50-1/100000\), without maximality or surjectivity. [Standalone exact scalar checks](verify_subthreshold_andrasfai.py) · [Replay](subthreshold-andrasfai-replay.json).
