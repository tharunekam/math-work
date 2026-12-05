# Bounded discrepancy at every fixed decimal shift

**Theorem.** Let D(m) be the adjacent absolute decimal difference number. For every fixed integer p≥1 and every C≥0, only finitely many nonnegative triangular integers m satisfy |D(m)−⌊m/10ᵖ⌋|≤C. The case p=1 and its exact equality classification are proved in RESULT.md. The following proof treats p≥2. It makes no assumption that D(m) itself is triangular.

## Prefix dynamics

Let E(x)=D(x)−⌊x/10ᵖ⌋. Maintain the last p digits of x as a window, padding on the left with zeros for a short prefix. If b is its oldest digit, u its newest digit and a the appended digit, then

    E(10x+a) = 10E(x) + |u−a|−b.

Indeed ⌊(10x+a)/10ᵖ⌋=10⌊x/10ᵖ⌋+b. The integer correction is between −9 and 9. For a one-digit input the discrepancy is zero. A nonzero discrepancy never changes sign or returns to zero. At |E|≥2 we have |E(new)|−1≥10(|E(old)|−1), so a word ending with |E|≤C has bounded length after first reaching magnitude 2.

After first leaving zero the time spent at magnitude 1 is also bounded in terms of p. At E=+1 a stationary transition must have b=9 and a=u. If p such transitions were made starting at the first positive prefix, all p digits in its window would have to be 9, since they would each be discarded in these transitions. It entered E=+1 from E=0. Having p≥2 trailing nines would make the last edge zero, so the discrepancy upon entry would be minus the old discarded digit, which cannot be +1. At E=−1 a stationary transition requires b=0 and |u−a|=9. If p+2 stationary steps were made, at least the first two appended digits would also be discarded as zeros, but these are adjacent and must differ by 9. Thus there are at most p+1 such steps. The same reasoning covers prefixes padded on the left. The suffix after E first leaves zero therefore has bounded length depending only on p and C.

## Only one repeatable block

At E=0 create a directed graph with the 10ᵖ windows as vertices and an edge for each append retaining E=0. Every window has at most one predecessor. Indeed a target window determines the outgoing appended digit and the previous newest digit from its last two entries. The discarded digit must equal their absolute difference, and all other predecessor digits are the first p−1 entries of the target. In particular, two distinct cycles cannot occur on one path, and a path outside a cycle cannot enter one: an entry vertex would have two predecessors. Once a path leaves its cycle it visits fewer than 10ᵖ additional distinct states. Thus, allowing all initial states, the digit words emitted by bounded-discrepancy paths belong to a finite union of languages U Vᵏ W, with U,V,W fixed strings, V nonempty, and k≥0. One can include all bounded-length words as separate cases; the initial leading digit of a positive integer stays in U.

Write ℓ=|V|, s=|W| and u,v,w for the integer values of these words. With q=10^ℓ, the resulting integer is

    A·qᵏ+B,    A=10ˢ(u+v/(q−1)),    B=w−10ˢv/(q−1).

The leading digit ensures A>0, and both denominators divide the odd integer d=q−1. In particular d(8B+1) is an odd, nonzero integer.

## Integral-point reduction

Write k=3h+r with r∈{0,1,2}. If Tₙ=Aqᵏ+B, put L=8dAqʳ, K=d(8B+1), X=qʰ and Y=2n+1. Then dY²=LX³+K with nonzero integers d,L,K. Writing U=dLX and V=d²LY gives the integral Mordell curve

    V² = U³ + d³L²K.

The constant is nonzero. Siegel's theorem implies that this curve has finitely many integral points; see the reference in RESULT.md. Different h give different U. Taking the union over three residue classes and finitely many fixed templates finishes the proof.

On the initial zero-discrepancy cycle reached from p identical nonzero starting digits c, the backward window map preserves digits in {0,c}. After dividing by c it shifts in the XOR of the two newest bits, an invertible binary linear map. This describes the possible repeated block in that case. It is not required by the finiteness argument.

The full conjecture remains open. A divergent discrepancy allows infinitely many triangular outputs and does not prove they exist.
