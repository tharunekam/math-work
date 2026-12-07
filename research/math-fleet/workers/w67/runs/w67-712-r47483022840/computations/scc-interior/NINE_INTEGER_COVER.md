# Intermediate integer-lattice certificate on nine vertices

This independent route handles nine equal B weights \(w\) with every A mass a positive integer multiple of \(w\). It uses the conversion and two-row argument of NINE_REAL_COVER.md. The per-vertex B dual need only satisfy \(y_i\le3(1-jw)_+^2+q_i j w\) for positive integers \(j\) and zero, since \(U_{b_i}/w\) is integral. For \(j\ge\lceil1/w\rceil\) the deficit vanishes and the linear term is nondecreasing. The charts normalize \(t=1\).

The first set covers \([0,1/2]\), using unrestricted cardinality prices outside \([9/50,23/100]\) and cardinality denominators capped at four within it, under the condition that all selected AAB paths have at most four completions. The second covers just the central interval, requiring a pair with \(|E\setminus F|\ge5\), \(F\setminus E\ne\varnothing\). There are 9,975 such labeled ordered pairs. These two alternatives exhaust the possible selected covers. The high-\(w\) and small-total cases are as in MIXED_CARDINALITY_PRICES.md.

Run `node verify_nine_integer.mjs`. The two independently checked receipts record 9,576,000 pair comparisons, 1,033,216 row comparisons, and 109,557 positive-integer degree comparisons. NINE_REAL_COVER.md removes the integrality restriction and needs a smaller certificate.
