# A finite two-column nonrepetition bound

For singleton Rule 30, fix adjacent columns (c,c+1) with (c) a nonnegative integer and two starting ages (T<U). The two windows disagree at column (c+1) before relative tick (c+U), or at column (c) by relative tick (c+U). For the center and its immediate eastern neighbor at starting ages 0 and (p>0), a discrepancy occurs by tick (p). This bounds a paired observation. Center-only nonperiodicity remains open.

The proof works for arbitrary forcing on the western half. Rule 30 is invertible in its western input. From (D+1) adjacent boundary readings and (D) driver readings, one recovers the (D+1) initial western cells. If the westernmost black cell begins at index (H), then it is at (H+t) at age (t). The two rows at ages (T<U) differ at index (H+U), which gives the bound. In the permanent white-wall model, the boundary is the parity of (F(n)=(n\mathbin{\mathrm{shr}}1)\operatorname{xor}(n\operatorname{or}2n)). A positive seed has (H=\lfloor\log_2 n\rfloor).

The coefficient and additive boundary convention are sharp in this white-wall setting. With (n=(4^{k+1}-1)/3), one has (H=2k) and (3n+1=2^{2k+2}). Its trace begins with (2k+2) black ticks, followed by white. Starting ages 0 and 1 agree through relative tick (2k) and first differ at (2k+1=H+1).

Jen's and Kopra's earlier adjacent-column results and the sponsor's 2-adic finite-prefix correspondence supply the historical context. The direct finite bound, indices, and sharp family above are the scope of this worker module. See [the pinned source comparison](source-comparison.md). The separately checked 17-tick sharp finite transition obstruction concerns another theorem.

The independent integer replay exhausts 43,690 finite readout windows with 131,070 outside extensions and compares 227,106 parity-window pairs. The singleton spacetime comparison directly checks 3,774 windows. The alternating-family replay includes 128 sharp seeds. The mathematical source is staged for the pinned stock kernel.
