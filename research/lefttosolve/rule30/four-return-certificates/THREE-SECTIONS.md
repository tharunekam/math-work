# Three white sections in an anchored Rule 30 trajectory

For every integer lag from 1 through 1,024, consider an initially white first track A and any second track B with B(0)=1. Ask whether A can be white on the entire spatial ray at both later times d and 2d. **Exactly one lag admits such an input. At d=4 the unique second track is the infinite repetition of 10010**, with its first 1 at the anchor. At each of the other 1,023 lags the obstruction already appears in at most 31 sites. Lag 1,024 attains the 31-site obstruction. The complete table gives the sharp first impossible width for each lag.

The 5-periodic spatial input at lag 4 can also be distinguished from the genuine singleton phase. At width seven the anchored pulse orbit has period 64. Its simultaneous white-A second words, encoded with the anchor as low bit, are 1, 105 and 85. The 5-periodic input has low seven-bit word 41. A direct calculation at width eight finds exactly one triple-white starting phase, time 56 modulo 64. At width nine the pulse has period 256, and none of its phases has three white sections four ticks apart. This gives the sharp nine-site cutoff in that physical phase test.

These statements concern white returns of the two-track diagonal system and the indicated projections of the singleton orbit. The density of the original center column remains open.

## A finite decision for any fixed lag and number of observations

Let k≥1 and d≥1. Observe the initially white section and its k translates by d, up to time T=kd. Consider one spatial column through times 0,…,T−1. Its signature consists of the ternary symbols (g,B), where g=A∨B. To extend one site east, cumulatively XOR the western g history, beginning with eastern A(0)=0. This reconstructs eastern A through T. Next cumulatively XOR eastern A(t+1)∨western B(t), with either choice of eastern B(0). These two choices generate all possible continuations.

For every continuing column, western g has even parity in each d-tick block because eastern A is white at both ends. At the first tick of each block western A is white, so g=B there. Choose the last d−1 ternary symbols of a block. The parity requirement fixes its first g and therefore its first B. This gives at most 3^(k(d−1)) continuing signatures.

A second upper bound uses the allowed time transitions in the column itself. If its next A is one, B flips. When A remains zero, B stays fixed. In a transition from one to zero either next B is possible. With B at the initial tick prescribed, the matrix counting transitions by old and new A is bounded entrywise by [[1,1],[2,1]]. Consequently a d-tick block beginning and ending at A=0 has at most u_d choices, where u_0=u_1=1 and u_(d+2)=2u_(d+1)+u_d. Equivalently u_d=((1+√2)^d+(1−√2)^d)/2. Including both possible initial B bits gives at most 2u_d^k valid temporal histories.

Set C=min(3^(k(d−1)),2u_d^k). A valid spatial word of width C+2 contains C+1 continuing columns. Two have equal signatures, and the segment of transitions between them can be repeated to give an infinite anchored witness with an eventually periodic initial B word. Conversely, such a witness gives valid words at all widths. Thus failure for all infinite anchored inputs can always be detected at a finite width no greater than C+2. For d=4,k=2 the exact finite graph is much smaller than either general bound.

## Independent checks

The first program interns ternary signatures, strips vertices in topological order to detect cycles, and computes the longest path whenever the reachable graph is acyclic. The full sweep processed 41,382 reachable signatures across the 1,024 lags. At d=4 the graph has 25 reachable signatures. Its unique infinite label sequence is the prefix 1001 followed by repetition of 01001, equal to repetition of 10010.

The second program uses ordinary arrays of individual pair values, advances one clock tick at a time, and explores the spatial prefix tree without interning at every finite lag. It reproduces all 1,023 obstruction widths. At d=4 it builds its own full-history graph with 29 reachable vertices and 9 vertices on infinite paths. Its only infinite label sequence consists of the prefix 10010 followed by repetitions of the same word. The scalar pulse evolution checks the seven-, eight- and nine-site physical tests independently of both graph counts.

From this directory, run `node verify-three.js` to recompute the checked table. The numerical result is supported by two exhaustive programs. The mathematical decision bound above also applies outside the computed range. The earlier singleton phase congruences already excluded three physical returns at these short lags after passing to sufficiently many sites. The new classifications allow an arbitrary anchored second track and identify the one exceptional infinite word.
