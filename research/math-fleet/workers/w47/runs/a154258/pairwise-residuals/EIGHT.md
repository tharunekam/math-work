# Sharp threshold for eight pairwise coprime odd residuals

Every n ≥ 92 has eight distinct admissible Fibonacci shifts whose residuals are odd, at least three, and pairwise coprime. The last failure is n = 91. This guarantees eight different odd prime divisors for all those n, and it places each pair of residuals in coprime integers. Some or all of the residuals could be composite.

The large-input proof uses shifts at most 1,051, so it applies from 1,054 onward. If two residuals associated to shifts x and y share an odd prime p, then p divides the nonzero difference |x−y| and n equals x modulo p. Each node gives eight shifts. Every compatible bad residue goes to a previously checked child under that congruence. The terminal nodes certify their families under all assignments on their incoming paths. The verifier factors each small difference independently and checks that the children exhaust exactly its possible conflicts.

The compressed certificate has 49,989 even-input nodes and 22,461 odd-input nodes. The independent checker traversed 86,826 even and 41,229 odd residue contexts, verifying 3,585,540 shift pairs. In the finite prefix through 1,053 it reconstructs 1,007 successful witness families. The complete list of admissible residuals at 91 is 11, 27, 35, 45, 53, 61, 63, 65, 69, 77, 79, 81, 85, 87 and 89. Every eight-element subset contains a pair with common divisor greater than one.

    gzip -cd eight-adaptive.json.gz > eight-adaptive.json
    python replay-adaptive.py eight-adaptive.json eight-small.json

The uncompressed certificate has SHA-256 33c2f3899b76a980b6ca797b163659edcc1bc5c5ca30c6a98a1714b87b0cc62b. To regenerate the graph, give the C++ program all admissible shifts at most 1,100 in ascending order, one input parity at a time. Its arguments are 8, 9 and 50, the requested size, maximum unresolved conflict count, and recursion-depth limit. The script pack-tree.py combines the two solver outputs and merges identical node records. The checks use exact natural-number arithmetic.
