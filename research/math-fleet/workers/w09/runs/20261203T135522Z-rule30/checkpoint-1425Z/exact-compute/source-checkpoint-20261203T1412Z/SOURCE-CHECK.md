# Exact checks of the Rule 150 horizontal-pair parity

Let $H=2^k$, $s=H+r$, $L=(4^a-1)H$, with $0\le r<H$. From $v_0=0$ the checker evolves

$$v_{i+1}=S v_i + b(s+i,\cdot), \qquad b(t,p)=x(t,p)x(t,p+1),$$

where $S$ is Rule 150 and addition is XOR. Every forcing term is taken directly from the exact Rule 30 row. The checker compares $v_L(0)$ with the center difference $c(s+L)+c(s)$. A second calculation evolves a Rule 150 impulse from the origin to build the individual kernel masks and computes the parity of their intersections with the forcing terms in reverse age order.

All three bits agree for each of 126 tests covering $k=0,\ldots,5$, $a=1,2$, and every offset $0\le r<H$. The largest row used here is 543. The script also checks each sign and each diagonal in the symbolic growing-strip cancellation, at every applicable cutoff $d$ in this range. All 680 individual parities vanish. The summed event counts for these overlapping tests are 7,716, so these cancellations include nonempty source sets. The rightmost pair at $p=t$ is empty by support.

## First differing offsets in complete blocks

In this table each list starts at $k=0$ and proceeds consecutively to the indicated last exponent. A dash denotes complete equality of the two observed blocks. The computation includes every pair $(k,a)$ for which the entirety of both blocks lies at age at most 65,540.

| $a$ | Last $k$ | First $r$ such that $c(H+r)\ne c(4^aH+r)$ |
|---:|---:|---|
| 1 | 13 | —, 0, 1, 0, 1, 0, 2, 0, 1, 4, 5, 0, 0, 3 |
| 2 | 11 | —, —, 2, 2, 1, 2, 1, 0, 1, 0, 0, 0 |
| 3 | 9 | —, 0, 3, 0, 3, 2, 1, 1, 0, 0 |
| 4 | 7 | —, —, 1, 0, 3, 0, 0, 1 |
| 5 | 5 | —, —, 1, 1, 0, 0 |
| 6 | 3 | —, 0, 0, 1 |
| 7 | 2 | 0, 0, 2 |
| 8 | 0 | — |

All 43 tested complete blocks with $k\ge2$ contain a mismatch. All 36 tested blocks with $k\ge3$ contain one in $k-3\le r\le H/2+1$. The JSON records the first such offset for each block. These observations verify the finite data. The central missing step is to prove suitable mismatches at arbitrarily late scales for every required multiplier.

Run `python check_source_bridge.py` to reproduce `source-bridge-receipt.json`. The general symbolic assertion and its attribution are in `rule30/dyadic-symbolic/SOURCE-PARITY.md`.
