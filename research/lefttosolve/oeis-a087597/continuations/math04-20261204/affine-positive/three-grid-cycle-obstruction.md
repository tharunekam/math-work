# A periodic orbit cannot give the same difference word on an active translated three-grid

The local prefix test allows three equally spaced input tails to share their first difference digits. The entire periodic word cannot be shared when a power-of-ten shift on the input produces that three-grid and the same shift leaves the difference word stationary. In the notation of the [prime-order descent](prime-order-descent.md), this strengthens the three-primary bounds to
\[
        2\max(v_3(d),v_3(e))\le2+M_3.
\]
It supplements the earlier bounds; the earlier finite CRT exclusion remains independently valid in its reported scope.

Suppose a shift of \(H\) digits acts on an input tail \(x\) by adding \(s/3\) modulo one with \(s=1\) or 2, and fixes the eventual output word. Take the initial position sufficiently late to be in the periodic parts. The two other tails are \(x+1/3\) and \(x+2/3\) modulo one. They are successive \(H\)-shifts up to their ordering: after each ordinary digit shift, the translation is still \(s/3\), since \(10\equiv1\pmod3\). At every ordinary digit position all three tails must therefore give the same absolute difference from their first to their next digit.

Keep the labels of the tails fixed in the order \(x,x+1/3,x+2/3\), without sorting. A state contains the three first digits \(a=(a_0,a_1,a_2)\); its successor contains the three next digits \(b\). An allowed edge requires all three numbers \(|a_j-b_j|\) to coincide. To enumerate every geometrically possible edge, partition \(0\le x<1\) into 300 half-open cells of width \(1/300\). On each cell all three two-digit prefixes are fixed; shifts by \(1/3\) and all two-digit decimal cell endpoints lie on this common grid. Evaluating at the midpoint gives the exact two-digit prefix
\[
    u_j=\left\lfloor\frac{(2i+1+200j)\bmod600}{6}\right\rfloor
       \qquad(0\le i<300,\quad 0\le j<3).
\]
The tens and units of the three \(u_j\) give \(a,b\). Every actual indefinitely continued word traces a path in this graph.

There are 30 vertices and 60 distinct allowed edges. Among the 21 strongly connected components, precisely three contain a directed cycle. They are
\[
     C=\{(i,i+3,i+6):0\le i\le3\}
\]
and the two cyclic rotations of the three coordinates of \(C\). Each is a directed complete graph with self-loops. In particular a state on a cycle and either nontrivial coordinate rotation are never in the same component. These finite facts are verified by enumerating 300 cells, all edges, and directed reachability from each vertex. [Exact graph computation](three_grid_cycles.py) · [Graph receipt](three-grid-cycles.json)

After \(H\) ordinary shifts the state must be a nontrivial cyclic rotation of its starting state. After \(3H\) it must be the starting state. They would therefore lie on the same directed closed walk, contradicting the component calculation. This proves the claimed exclusion.

To apply it to the valuations, suppose the maximum three-primary exponent from the two powers of three exceeds \(M_3\). A shift by \(L/3\), where \(L\) is the least common multiple of the full periods, makes every non-three component stationary and makes at least one three-component active. A fixed input cannot give an active output, and simultaneous active grids fail the exact sorted-block test already proved in the [largest-prime endpoint note](largest-prime-endpoint.md). The case of an active input with stationary output has just been excluded. Hence both pure three-primary order exponents are at most \(M_3\), yielding the displayed symmetric inequality by \(\operatorname{ord}_{3^k}(10)=3^{\max(0,k-2)}\).

For joint largest prime 487, \(M_3\le5\), so neither denominator can include \(3^4\). This removes the remaining input \(81\cdot487\) symbolically as well. For joint largest prime \(Q=56{,}598{,}313\) and input \(d=3^hQ\), the general prime table gives \(M_3\le5\), so \(h\le3\). If \(h\ge2\) here, the input period has three-adic exponent at most four and cannot support \(487\mid e\), whose order would have three-adic exponent five. With 487 absent from both denominators every allowed other prime has order with three-adic exponent at most one. The strengthened inequality then gives \(h\le1\), contradicting \(h\ge2\). Thus this whole subfamily reduces to \(d=Q,3Q\), whose separate exact tests both yielded no endpoint at joint largest prime \(Q\). [First exceptional case](exceptional-q.md) · [Composite exceptional case](exceptional-three-q.md)
