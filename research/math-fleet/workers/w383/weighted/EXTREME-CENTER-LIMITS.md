# What extreme center bias would force locally

Consider any Rule 30 trajectory on the integer line. Write $B_i(N)$ and $W_i(N)$ for the black and white counts at site $i$ in times $0,\ldots,N-1$. Each obeys $B_i+W_i=N$. These estimates apply to the single-black-seed trajectory as a special case.

## Same-parity comparisons

The following finite inequalities have small telescoping-potential certificates:

|Color counted|To site $i+2$ from $i$|To site $i$ from $i+2$|
|---|---|---|
|White|$W_{i+2}\le6W_i+7$|$W_i\le2W_{i+2}+2$|
|Black|$B_{i+2}\le6B_i+6$|$B_i\le4B_{i+2}+3$|

All hold for any interval after translating the time origin. The potential for the reverse white inequality is just the sum of the white indicator at $i+1$ and the black indicator at $i+2$. For example, if $a,b,c,d$ are consecutive colors and $F(a,b,c)=a\mathbin{\rm xor}(b\lor c)$, write $P(b,c)=[b=0]+[c=1]$. Then
$$P(F(a,b,c),F(b,c,d))+[a=0]\le P(b,c)+2[c=0].$$
Checking the 16 Boolean inputs and summing over time proves the reverse white bound with boundary charge at most two. The remaining potentials have 32 entries (white forward), 64 entries (black forward) and 8 entries (black reverse). The exact checked-in Lean sources are TwoStepTransfer.lean, TwoStepReverse.lean and TwoStepBlack.lean in this directory. Separate explicit orbits establish sharp constants for both white inequalities. For black forward the displayed pair is an upper certificate; its sharpness is not established.

Fix any sequence $N_j\to\infty$. For either chosen color, its fraction in the first $N_j$ observations tends to zero at one site **if and only if** it tends to zero at every site of the same parity. Induct on the number of strides of length two, divide the corresponding inequality by $N_j$, and use that its additive term is constant. A fixed time translation affects these statements by at most a bounded number of samples.

## Fixed configurations in empirical limits

If the center is almost always **black** along that sequence, every fixed even site is almost always black. The independently kernel-certified adjacent transfer $B_{i+1}\le5W_i+5$ implies every odd site is almost always white. In any prescribed finite space-time window, the fraction of time translates that disagree with the black-even checkerboard tends to zero by the finite union bound.

If the center is almost always **white**, every fixed even site is almost always white. For an even site $e$, if both $x(t,e)$ and $x(t+1,e)$ are white then Rule 30 at that site gives $x(t,e-1)=x(t,e+1)$. Thus on almost all sampled times, all odd sites in any fixed spatial interval agree. If the two even neighbors of any odd site are white, a Rule 30 update keeps the odd site's color unchanged. Applying the same finite union bound to a fixed space-time window shows that on almost all translates the window is either all white or the white-even checkerboard. The proportion of time in these two alternatives can vary with the subsequence. In particular each subsequential limit of the empirical distributions is a convex combination of the all-white configuration and the white-even checkerboard. The almost-always-black alternative has only the black-even checkerboard limit.

David L. Condrey’s September 2026 preprint *Finite Configurations Cannot Generate a Constant Trace in Rule 30* (arXiv:2609.09431) classifies exactly constant traces from their two initial half-lines and proves sharp bounds on constant prefix lengths for finite support. The comparison estimates above apply also when the rare color occurs infinitely often. https://arxiv.org/abs/2609.09431

This is a conditional classification for extreme empirical bias. It does not show that either extreme occurs or cannot occur for the single seed. It does not establish the intermediate density $1/2$ on the registered prize problem.
