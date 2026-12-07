# Deterministic upper bounds for primitive triple primes

For prime p, support product D, square-index phase j and primary index residues 2 and 4 modulo 6, the code visits each ordered Fibonacci pair with its exact multiplicity. It first reduces the sum modulo p, then groups the resulting residues by each of two positive integers M. Any one residue class modulo p fits entirely inside one bucket for each M. Hence the largest bucket counts upper-bound, respectively, the two primary-index side counts and their sum. Taking the smaller bound from the two partitions remains valid. No distribution or independence premise is used. Restricting a fiber to fixed complementary coordinates can only lower each count, so all seven masks inherit these upper bounds.

The implementation tests the exact Fibonacci state period, checks the complete 2D² mass (D² on each side), and verifies any reused square-index phase by an explicit translation between sorted residue multisets with multiplicities. The worker's separate factor certificates establish primality. Values in the bounds array are upper bounds. Denominators and survival bounds are handled separately by the matching replay.

Run `node replay-global-triple-projections.js global-triple-projections-01.json` from this directory.
