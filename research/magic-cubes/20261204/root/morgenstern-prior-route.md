# Prior work on the rational cube-difference construction

Checked 2026-12-04. This note records attribution and scope, not a solution.

Lee Morgenstern described the rational elliptic-duplication approach to the semi-magic cube problem in the public discussion [Magic Prize-Winning Formula](https://groups.io/g/UnsolvedProblems/topic/99863667). Starting with three representations of one cube difference gives six entries; further rational points on the two transverse difference curves can close the grid if their required coordinates coincide. His subsequent [The 9th Cube discussion, on this topic index](https://groups.io/g/UnsolvedProblems/topics?after=1702569967030262680&page=21) expresses the task as completing the final cube in an eight-cube additive array.

Our elliptic constructions use this established type of reduction. They do not establish priority for the general method. The group's finite searches, regardless of their numerical height, do not establish the impossibility asserted informally in that discussion. The exact global existence question remains open in our work.

The current target and its full statement remain [MagicSquares.exists_semi_magic_square_cubes](https://lefttosolve.com/p/MagicSquares.exists_semi_magic_square_cubes), pinned in the [Formal Conjectures source](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/MagicSquares.lean). The [historical prize report](https://plus.maths.org/os/latestnews/may-aug10/magic/index) offers €1,000 and champagne for Main Enigma 3; this research run has not reconfirmed a current payout commitment.

The separate 2019 Ibrahim–Salman article discussed in earlier notes does not supply a valid refutation: its use of the normal consecutive-integer magic constant and unsupported residue restriction does not apply to arbitrary distinct positive cubes. No SOLVED ELSEWHERE report was made from it.

Any future publication must distinguish the full nine-cube result from the standard elliptic construction, existing bounded searches, and auxiliary function-field or fixed-core results. All six line sums, positivity and all-nine distinctness must be independently checked, followed by the unchanged official Lean checker and actual canonical landing.
