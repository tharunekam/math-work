# Conditional black-run exclusion

The staged moving-pair certificate gives a white-ended run threshold

\[
 B(j)=\left\lfloor\frac{20j+10}{3}\right\rfloor .
\]

The existing pulse geometry transfers this threshold to a shared eastern trace for \(4j\) ticks after the white endpoint. This geometric implication reuses the published Rule30PulseRelay construction and the local checked recurrence interface.

For a singleton trajectory with a putative eventual center period \(P\), a black run of length \(r<P\) is excluded when

\[
 5P+23\le 8r.
\]

The exact source keeps `FiniteLaw` as an explicit hypothesis. The arithmetic module also proves that the integral constant 23 is minimal for this run-length threshold. At \(P=42,r=29\), the condition with constant 22 holds while the required threshold is 30.

The numerical arithmetic replay checked 18,718,763 sufficient inequalities and 500,500 pulse-readiness inequalities. The new Lean modules await their first stock-kernel check.

A direct least-significant-first ROBDD composition for the nine-tick source pattern 19 reached the one-million-node bound after causal truncation. The existing integer certificate remains fully replayed. The next verification approach uses the standard LRAT checker with kernel reduction, whose small calibration is queued.

The canonical center-column theorem remains open.
