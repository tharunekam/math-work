# Root review of the strict rational-length corollary

Reviewed `concurrent_review/strict_rational_lengths.md`, SHA-256 `8594bc4259e9c1afbbf948066a874deed5b3f70d9cb58cc7fc8ff85a0a7e19b1`, and `four_true_lengths.py`, SHA-256 `236654133a4c45152abd8b853c164ee1b32c01a73d6bcf93e5552aa1982d30de`.

The already reviewed true-length descent is sufficient to force every pin to see every global value if d=floor(n/2): for odd cardinality the rational-coordinate branch is impossible, and for even cardinality its average equals the available global count. Every site is then a diameter endpoint and exposed. The published convex equality classification applies to the resulting strictly convex polygon. The manuscript correctly treats n4 and n6 separately from the n>=8 even classification.

Every regular grid case contains first and second chord lengths, whose ratio is the algebraic integer 2cos(pi/m) strictly between one and two, and thus irrational. Root independently ran the four-site script successfully. All62 nonconstant binary edge assignments give exactly the eight listed monic factors; for a rational squared ratio greater than one the only candidates are two and three, neither a rational square. The n6 exceptional case uses the two-distance four-site subset specifically identified in the cited Erdős--Fishburn Lemma2 and Figure1; this published classification is an external prerequisite, not asserted to have been re-proved by the 62-mask computation.

Accepted conclusion, subject to the stated published convex classification: n>=4 general-position sets with rational true-length ratios determine at least floor(n/2)+1 distinct distances. The assumption is on true lengths, and no analogous strict statement for all real sets is claimed.

Observed root command: `python research/resume_20261204/concurrent_review/four_true_lengths.py`, exit0. Output: `62 labeled masks; distinct monic determinant factors: x, x + 1, x - 1/2, x - 1/3, x - 2, x - 3, x**2 - 3*x + 1, x**2 - 4*x + 1`.
