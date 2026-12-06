# Three natural inputs for both R2 hypotheses

Hee-San's R2 splits the western half according to the repeating driver's adjacent or isolated black ticks. The worker declaration compares both upstream statements after the four occurrences of $\mathbb{N}$ in each declaration are spelled explicitly as Lean's Nat. The original R2 and the provenance receipt record the exact source bytes. [Upstream R2](https://github.com/lefttosolve2/open-math-agents/blob/f9ff0efb5ed636f4c853c48b9ca2b80dac647ca7/reductions/Rule30.centerColumn_not_eventually_periodic.R2.lean) · [Declaration comparison](both-r2-provenance.json)

Choose $p>0$, an integer $0<z<2^p$ encoding the repeating word, and any initial integer $n\ge0$. Write $b_t$ for bit $t\bmod p$ of $z$. Start $x_0=y_0=n$ and put

$$
\begin{aligned}
x_{t+1} &=(x_t \mathbin{\mathrm{shr}}1)\mathbin{\mathrm{xor}}\bigl(x_t\mathbin{\mathrm{or}}(2x_t+b_t)\bigr),\\
F(x)&=(x\mathbin{\mathrm{shr}}1)\mathbin{\mathrm{xor}}(x\mathbin{\mathrm{or}}2x),\\
y_{t+1}&=F(y_t)\mathbin{\mathrm{xor}}(b_tb_{t+1}).
\end{aligned}
$$

The conjunction of R2.H1 and R2.H2 is equivalent to the assertion that $x_t\ne y_t$ for some $t$ for every such triple. Only three natural numbers are universally quantified. At an isolated black driver, the additive pulses vanish. At two consecutive black ticks, the additive pulse flips precisely the low bit in the companion update. Higher bits agree whenever the input row agrees.

For every temporal driver, even without periodicity, the rows agree through time $h$ precisely when all black ticks strictly before $h$ obey the avoidance law. A first violation at $h$ produces the first separation at $h+1$. Every finitely supported initial western row has a natural-number representation valid for the entire future array.

The scalar reference tested 2,023,424 one-step comparisons and the first separation of 31,616 word/seed pairs, including both driver classes. All sampled pairs separated within the 64-tick test. The unrestricted arithmetic assertion is open. The worker's finite-horizon and equivalence proofs are pending stock Lean verification.

The sponsor already defined the physical effective boundary as the consecutive-black indicator. The worker’s comparison uses an additive companion and tests the exact first violation. [Earlier source and coordinate comparison](source-comparison.md)
