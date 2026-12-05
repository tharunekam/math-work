# Uniform ordinary-integer rows on windows of growing multiplicative width

Suppose a sequence of finite cyclic models supplies T⊂{0,…,M−1} with every ordered modular count in (1+o(1))λ, uniformly in the row, where λ→∞ and λ=o(log M). The finite cyclic construction gives this parameter range by increasing its number of slopes and its number of low-digit copies slowly. The following transfer only uses the stated cyclic bound.

Set L=(log M)/λ, J=⌈L³⌉ and K=⌊exp(√L)⌋. In particular L→∞, K/J→∞, and log K=o(log M). There is a finite I⊂{0,…,K} whose ordered ordinary counts satisfy r_I(s)=(1+o(1))L uniformly for J−1≤s≤K.

To construct I choose independent bits with p_i=min(1,√(L/(π(i+1)))). Without clipping, the product sum at row s equals L/π times Σ_{i=0}^s 1/√((i+1)(s−i+1)), whose limit as s→∞ is π by the arcsine integral. Convergence also follows by truncating both endpoints at relative distance η, bounding each removed portion by O(√η), then taking η↓0. Clipping affects only pairs with at least one index O(L) and loses O(L√(L/s)) uniformly for s≥J−1. The diagonal replaces p_i² by p_i and changes the mean by at most 1. Thus E r_I(s)=(1+o(1))L uniformly on the interval. Each row is twice a sum of independent off-diagonal Bernoulli variables, plus at most one diagonal bit. The Chernoff bound at deviation L^(7/8) costs O(exp(−c L^(3/4))) per row. Since there are at most exp(√L) rows, one I meets all these bounds.

Put B=T+M I. For 0≤r<M, let a(r) count the pairs t+t'=r in T, and let b(r) count t+t'=r+M. For n=Ms+r the exact ordinary formula is

    r_B(n) = a(r)r_I(s) + b(r)r_I(s−1).

In particular every n from MJ through MK has r_B(n)=(1+o(1))λL=(1+o(1))log n uniformly, since a(r)+b(r) is the flat cyclic row and log n/log M→1. This is one contiguous interval, with its ratio of endpoints tending to infinity.

The construction produces one infinite set with this property on infinitely many such windows. Inductively take d greater than all elements and window endpoints committed in previous stages, and choose the next M so d=o(M) and the number of old elements is o(log M); both are possible along the cyclic model sequence. Adjoin d+B. On [2d+MJ,2d+MK] the new–new count has the stated asymptotic, the old–old contribution vanishes, and the two orientations of old–new pairs add at most twice the number of old elements. Future stages put every element above this window. Taking the union therefore preserves uniform convergence of r_A(n)/log n to 1 on these windows. The construction leaves the intervals between successive scales uncontrolled.
