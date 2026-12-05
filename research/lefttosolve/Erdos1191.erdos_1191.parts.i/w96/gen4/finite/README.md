# Improved finite upper bounds for dyadic Sidon ranks

For horizon $H$, $d_H$ is the minimum, over increasing Sidon lists of $2^H+1$ natural numbers, of the largest dyadic ratio $a_{2^k}/((k+1)4^k)$ for $0\le k\le H$. The following witnesses give upper bounds.

| $H$ | Earlier upper bound | New upper bound | Attained at $k$ | Last mark | Positive differences | Unordered sums, including doubles |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 11 | 5/4 | 352937/294912 | 8 | 58,487,555 | 2,098,176 | 2,100,225 |
| 12 | 261937/131072 | 45055/28672 | 6 | 320,565,982 | 8,390,656 | 8,394,753 |

The searches vary a cyclic Sidon construction and its exceptional marks. For a prime $p$, primitive root $g$, unit $u$ modulo $M=p(p-1)$, and translation $s$, take residues

$$r_i=\big(u\,[i+(p-1)((i-g^i)\bmod p)]-s\big)\bmod M, \qquad 0\le i<p-1.$$

The parameter file gives $H,p,g,u,s$ and the maximum search position, followed by the exceptional marks in insertion order. The reproducer inserts the exceptions, then visits $r_i+tM$ in increasing order. A mark enters the set only when its double and all its mixed sums with earlier marks are unused. Once a lift of a residue is accepted by the lift loop, later lifts of that residue are skipped. Sorting the resulting set and retaining its first $2^H+1$ marks reproduces the packet. Searching over phases and priorities is unnecessary for reconstruction.

An independent checker reads the final integers and sorts every positive difference and, separately, every unordered sum including doubles. An adjacent equality would reject the certificate. Exact rational arithmetic determines the maximum dyadic ratio from the reproduced list. The JSON receipts give the full rank table and the source and witness hashes.

Run the following from this directory with a C++17 compiler and Python 3.

```sh
python3 verify_packet.py 11
python3 verify_packet.py 12
```

Each command recompiles both programs in a temporary directory, reconstructs the list, checks all differences and sums, and compares the regenerated canonical JSON and receipt byte for byte. The packets establish the stated finite inequalities. The minimum at either horizon may be smaller, and the behavior at all horizons remains open.
