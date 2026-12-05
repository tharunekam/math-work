# Exclusion through 1597

The existing sparse-cover.cpp unconditional peeling routine was rerun at B=1600 (peeling only; the core is unchanged). The complete stdout is peel-1600.log. There are 250 odd primes, 65 peel groups, and exactly the same 49-prime core as at B=1500. Consequently both parity exclusions previously completed at B=1500 apply verbatim: the full 49-prime core was excluded in both 193- and 145-index windows, and now also has a reduced 42-prime proof on each parity using the conditional cuts, including the new FIXED-UNION.md route.

Independent replay: python replay-cosets.py 1600 peel-1600.log.
Actual output: primes 250 groups 65 core 49 exact refinements 43 cosets 6548 injective cosets 6356 split period checks 249.
All group costs were independently proved strictly below 1 by exact integer sort and Fraction. The C++ log and Python replay use different computation of the upper bounds. No new kernel theorem certifies this finite data.

The largest covering prime must therefore be at least 1601. With the previously established minimum of 25 distinct odd primes, the odd radical and step of any entire counterexample progression are at least 1845607155138387499014858268939070734035 (first 24 odd primes through 97 times 1601). This does not establish pointwise prime residual existence.

Exploration at B=1700 (largest 1699) produces the same 49-prime core plus 1601. The seven-prime 25-period cut cannot simply include 1601: with it removed in that cut the cost increases by 1 in each even-input cell. The full 50-prime core search at N=145 parity 0 timed out, so no exclusion beyond 1597 is claimed. The next useful computational step is a stronger core search or alternate conditional cut for this single added prime.

The final pinned 14-module check 47474617093 passed the complete exact dihedral square-collision iff and the symmetric minimum-of-slices pair-fiber bound; all reported axioms are among propext, Classical.choice, Quot.sound. The new mathematical squared-coordinate classification is now kernel-checked under the stated minimal-period and fixed-parity assumptions. No root proof or upstream submission.
