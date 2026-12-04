# Counting the negative cubes without finite Ramsey theory

In `NEGATIVE_OFFSET_CUBE_CONTRADICTION.md`, the signed-strip lower bound counts only labels whose singleton shifted total has **exact** rank \(q=H-1\). This permits taking \(K=k=H+1\) and replacing the homogeneous-subset step by the following direct argument.

Fix a negative \(d\) and any set \(E\) of \(k\) such labels. Every nonempty shifted subset has positive amount and original rank at most \(q\) by signed subset augmentation. Fix a protected label \(i\in E\). For every \(J\subseteq E\) with \(i\in J\) and \(|J|\ge2\), some \(s\in J\setminus\{i\}\) satisfies
\[
 g(d+\sum J)\le g\bigl(d+\sum(J\setminus\{s\})\bigr).
\]
Otherwise appending \(ps\) to the optimal payment for each deletion gives a payment of length at most the shorter face rank plus one. Strict increase forces this to be exactly the full face's rank, so uniqueness puts every \(ps\) with \(s\in J\setminus\{i\}\) in the single optimal multiset. Removing these distinct members leaves a representation of \(p(d+i)\) using at most \(q-(|J|-1)<q\) coins. This contradicts the singleton rank of \(i\).

By iterating the allowed deletion until only \(i\) remains, then reading the chosen labels in reverse, one obtains a path from \(d+i\) to \(d+\sum E\) whose ranks are all in \([1,q]\) and never increase. This works for every protected \(i\) separately. The orders of the paths can differ. At fixed top \(t\) the ordered path determines its set of added labels, which, upon sorting, is precisely the deleted-coordinate projection of the original increasing \(k\)-tuple. Therefore the same count \(|\pi_i\mathcal C_t|\le P_t\) and the same Loomis–Whitney bound apply. There is no need to count arbitrary orderings or choose one order that works for every protected label.

This removes the finite Ramsey theorem and the extraction of homogeneous faces from the full contradiction. The signed-subset and projected-path estimates and the analytic lower bound retain the hypotheses and scope of the preceding note. This is a pen-and-paper simplification; it does not by itself certify the root in Lean.
