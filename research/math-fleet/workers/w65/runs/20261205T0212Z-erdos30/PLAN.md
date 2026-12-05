# The maximum size of a Sidon set in an interval

The goal is to bound the absolute difference between h(N) and √N by a constant times N^ε for every ε > 0. Both bounds must hold for every sufficiently large integer N.

W38 checked 124 helper declarations against Lean 4.33.1. Its nearest-prime-power construction, cyclic difference-set cropping, and fourth-moment obstruction are prior work. The previous research head is f1e88cc446e43a621b01682565dfdbe8eb97506f. Its checker is https://github.com/tharunekam/math-work/actions/runs/47451979571.

For the upper estimate, examine the different lengths of sums of consecutive gaps in an integer ruler. A modular projection gives an exact diagnostic. For m>N, a collision modulo m between nonzero ordered differences can only occur when two positive differences add to m. Count such obstructions as m varies, including d=m/2.

For the lower estimate, seek an explicit set of distinct differences in intervals between finite-field construction sizes. Check possible extension or deletion steps on actual rulers and prove any bound before applying it to all N. Compare each proposal with W38's strip and stationary-ensemble obstructions.

For a second exact finite formulation, study the shortest interval supporting k marks. Its maximum-size inverse is a staircase function. Track each endpoint of a plateau so that a bound on that minimum length controls both signs of the original error.

The checked team inventory, pending index and search of 151 fork heads gave no full root proof. The project is in progress. Neither findings about a finite interval nor a one-sided bound complete the root. The clean official checker is due on a complete proof only.
