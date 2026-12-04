# The analytic diameter-cycle theorem begins at thirteen sites

The theorem in proof.md holds for every odd \(m=2h+1\ge13\). In particular a diameter cycle of length 13 using at most seven distances is regular. This gives a short alternative to the binary-word arithmetic certificate used in the sixteen-point reduction.

The chain, four-edge displacement and ordered six reversal types for \(\beta\le\pi/5\) in proof.md are valid unchanged. For \(\beta>\pi/5\) let \(\nu\) be the count of large angles in the diameter-star turn word. The total of all apex angles is \(\pi\), so \(\nu\le4\).

There cannot be exactly one large angle. Start the star immediately after that exceptional turn. Consecutive unit edge vectors are then \(e,ez,\ldots,ez^{m-1}\), with \(z=e^{i(\pi-\alpha)}\ne1\). Closure forces \(z^m=1\), so the last-to-first ratio also equals \(z\). Its positive turn is the same as all the others, a contradiction.

For \(\nu\ge2\), the total-angle identity gives
\[
 \alpha\le(\pi-2\beta)/(m-2)<3\pi/55<\pi/18.
\]
Consequently \(A(\beta)>3A(\alpha)\). Indeed \(3\sin(\pi/36)<\pi/12<3/10<\sin(\pi/10)\), with the last inequality following from \(\sin(\pi/10)=(\sqrt5-1)/4\). Since \(m>3\nu\), there is a zero run of length at least three. Thus 000 and 001 occur, together with either 010 or 011. The reverse-triangle bound, equal-endpoint cosine formula, and strict middle-angle comparison from the sparse-angle branch of proof.md give three different step-two lengths, which is impossible.

A remaining nonconstant period-three word would require \(3\mid m\), hence \(m\ge15\), \(t=m/3\ge5\), and \(h\ge7\). The rotations through \(\theta\) and \(2\theta\) both have nonzero chord factors as the first rotation has odd order \(t\ge5\). Steps 3 through 6 all exist. The propagation argument of proof.md thus excludes this case unchanged. This completes the stated extension.

As an application, let \(n=2d+2\) sites in general position determine at most \(d\) distances, with \(d\ge7\). A bare diameter cycle on \(2d-1\) sites would have at most \(((2d-1)+1)/2=d\) lengths and would be a full regular odd polygon by this theorem. Such a full odd \((2d-1)\)-gon can be extended only by its center while remaining within \(d\) distances ([one-point extension lemma, valid for every odd order at least five](../eisenstein/odd_polygon_extension.md)), whereas here three more sites are required. This case is excluded in every order \(d\ge7\). The separate treatment of diameter graphs with fewer than \(2d-1\) cycle vertices is still needed.
