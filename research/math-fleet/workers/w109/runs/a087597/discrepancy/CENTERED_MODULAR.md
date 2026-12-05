# One additional branching centered line is empty

There is no positive triangular input m=Tₙ with D(m)=Tⱼ and 41(2j+1)=2n+1. Together with CENTERED_CYCLES.md, this completely classifies 994 of the 1,003 reduced odd centered index ratios 0<u<v≤100. These 994 lines have the same 18 previously enumerated pairs in total. The nine remaining centered ratios are 3/11, 5/19, 9/19, 5/27, 1/49, 19/49, 9/67, 15/71 and 15/77.

For the ratio 1/41 the forward digit recurrence is K'=10K+1681|a−b|−a. Acceptance is K=−210. Construct the finite graph between −1681 and 1 from CENTERED_LINES.md, retain states both reachable from a canonical first digit and able to reach acceptance, and track the running digit sum modulo 3. A finite closure initialized by each first digit reveals that the only reachable accepting state and sum are (last digit 0, K=−210, digit sum 2 modulo 3). This is an all-length exclusion: every accepted word gives m≡2 modulo 3. Then 8m+1≡2 modulo 3, impossible for the odd square 8Tₙ+1=(2n+1)².

The independent verifier constructs the graph in the opposite direction and computes digit sums directly. It records the exact accepting set and state counts; no search in the size of n is used. The original 993-line calculation also passed a second implementation that reconstructs the graph backwards, reads all finite and single-cycle templates from the other end, and checks modular covers for scaled square sequences obtained from three literal concatenations.

A separate implementation works uniformly for any centered line, including primes dividing v. In state (b,K), all prefixes x satisfy x≡−K/u² modulo v². Subtract the canonical residue r of this class and track h=(x−r)/v² modulo a test modulus M. The update upon appending a is h'=10h+(10r+a−r')/v². At an accepting state the square to test is (8x+1)/v²=8h+(8r+1)/v². Closure over this finite product graph certifies the same exclusion at M=3. Each of the other nine lines separately admits some word passing each tested prime below 500 and the prime-power moduli listed in centered_residue.py. These need not be the same word across moduli, and the test does not establish a genuine solution.

Reproduction:
- python verify_centered.py centered_lines.json joint_centered.json
- python verify_centered_41.py
- python centered_residue.py 1/41 1/49 9/67 15/71 15/77 19/49 3/11 5/19 9/19 5/27
