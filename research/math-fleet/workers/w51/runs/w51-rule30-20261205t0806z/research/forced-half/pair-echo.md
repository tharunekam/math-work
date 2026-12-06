# Finite masked two-column nonrepetition

Let $s$ be singleton Rule 30, $c$ an arbitrary integral column, and $T<U$ two starting ages. Put $D=|c+U|$. At least one of the following holds.

* The two observations at $c$ differ at some relative tick $i\le D$.
* At some $i<D$, the cell $s(T+i,c)$ is white and the eastern observations at $c+1$ differ.

At $c=0$, this is already contained in desenyon's upstream R1 lemma _maskedDefect_. Hee-San's R2 credits and reuses that lemma. The sponsor’s finite masked Jen theorem covers the interior case at every integral cut. David Condrey’s earlier driven-left result supplies the white-wall estimate with m=H+1 and P=U−T. Here we also handle the pre-arrival case, compare independent drivers, and give an unbounded family attaining the estimate. Jen and Kopra give the classical background on adjacent columns and left expansivity. [Upstream R1 source](https://github.com/lefttosolve2/open-math-agents/blob/f9ff0efb5ed636f4c853c48b9ca2b80dac647ca7/reductions/Rule30.centerColumn_not_eventually_periodic.R1.lean) · [Sponsor source comparison](source-comparison.md)

For two western halves under arbitrary forcing, $D+1$ boundary readings and the driver readings at white boundary phases before $D$ determine the same $D+1$ western bits whenever the readings agree. Rule 30 is invertible in its western input. At each reconstruction step the next western cell follows from two readings of the current column and one of its eastern neighbor. A black current cell masks that eastern value.

With permanent white forcing, the boundary is the parity of the integer iteration $F(n)=(n\mathbin{\mathrm{shr}}1)\operatorname{xor}(n\operatorname{or}2n)$. For $n>0$, the two parity windows starting at $T<U$ differ by relative tick $\lfloor\log_2 n\rfloor+U$. A finite row advances its westernmost black cell by one site each tick. On the full line, the singleton's westernmost black cell lies at $-U$. When $c\ge -U$ this cell is $D$ places west of the boundary. When $c<-U$ the later window reaches $c$ after exactly $D$ ticks, while the earlier window is still outside the light cone.

For $n=(4^{k+1}-1)/3$, the westernmost black index is $2k$ and $3n+1=2^{2k+2}$. The trace begins with $2k+2$ black ticks followed by white. Windows starting at 0 and 1 first differ at $2k+1=\lfloor\log_2 n\rfloor+1$. These seeds attain the bound for arbitrarily large supports.

The independent replay checks 43,690 readout windows, 131,070 exterior extensions, 6,560 distinct masked signatures, 227,106 integer parity-window pairs, and 15,762 singleton spacetime windows at columns $-40$ through $30$. It includes 128 alternating extremizers. The source awaits pinned Lean verification. The unrestricted center-column problem and both R2 hypotheses remain open.
