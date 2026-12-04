## Checkpoint 12: rank-23 original-row construction and a third checked positive strip

The exact nine-entry cube-square theorem remains unsolved. No root checker
acceptance, submission branch, upstream PR, or landing is asserted.

- In Lean 4.33.1, CubeSexticStrip.lean proves that the positive integers
  (12597,6122883), (5556265,7374679), (734973,6126411) are all distinct
  and have the same horizontal difference of cubes. Kernel exit zero,
  empty stderr and no axioms; the earlier two checked reductions remain
  available. The optional cold rebuild of the original MagicSquares
  module for a direct-import wrapper timed out; that wrapper is not
  counted as checked. Neither calculation checks the original existence theorem.
- Two of the 24 new original rows have complete column group ranks
  11,1,11. PARI 3-descent bounds and eclib saturation give the central
  generator; the two outside groups use the full rank-eleven basis.
  A 24-row bounded experiment tested 4,275,640,512 comparisons, with
  matching independent native counts. A second test of the rank-23 cases
  covered 309,188,880 choices with |m| through 4096 and no independent
  bound on the last group. No local survivor in these domains.
- Ordinary finiteness: fixing the three pair-sum cube classes of a
  distinct positive original row allows finitely many projective rows,
  hence finitely many completions. Generic taxicab-surface Laurent
  monomials of arbitrary degree cannot supply six distinct positive
  projectively varying strip entries by polynomial identity. These
  arguments have been independently reviewed, not formalized in Lean.
- The cyclic-axis audit rules out two equal-class parallel additive gaps
  whose six normalized points belong to the same cyclic subgroup,
  including a rank-one common group. Its finite index residual, local
  height argument and independent arithmetic review are included.
- The ordinary rank-eleven directed-difference search and the 729 new
  degree-nine covering curves are recorded with reproducible finite
  experiments. At signed chart height 13 the new descent search of
  531,441 reduced charts left no candidate; controls and native replay
  are included. This does not exhaust the rational points on those curves.
- Producer packets for the genus-four symmetry and finiteness restrictions,
  the unbased degree bound, and the pure-sextic families are preserved
  with source and checks. They are ordinary research, not an audited
  exhaustive classification of all genus-four sources or a root proof.


Manifest SHA-256: `e94ea66a7e5344ac71786432f388b579d86dfb20d203c14825157a9944f23a7b`.
