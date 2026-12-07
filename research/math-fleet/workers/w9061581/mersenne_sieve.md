# Infinite residue classes in the Mersenne branch

For exponent e≥2 let n=2^e−1. Suppose the registered base-10 period divides n−1. Then 10^(n−1)≡1 modulo n.

For an odd prime q let d be the order of 2 modulo q. The factor q divides n exactly when d divides e. If q=5 this already contradicts the base-10 hypothesis. For q≠5 write t=ord_q(10)=2^v u with u odd, and put h=ord_u(2), where h=1 if u=1. Whenever d divides e, the necessary divisibility t | n−1 = 2(2^(e−1)−1) requires both v≤1 and h | e−1. These conditions use only congruences of the exponent e.

Use the fourteen verified primes 5, 7, 23, 31, 43, 71, 73, 79, 89, 127, 151, 911, 2731 and 8191. Their d values, and the h values required for conditional restrictions, divide 720720. Running through a complete residue system removes exactly 432840 classes, leaving 287880. These classes cover approximately 60.0566 percent of all exponents and cannot supply a counterexample to the registered Mersenne branch. Equivalently, these congruences give the upper natural density 287880/720720 for exponents whose Mersenne number passes the base-10 test.

The script computes each multiplicative order directly, checks primality by trial division and verifies the finite residue count. For an additional direct check it evaluates the original modular power for every excluded exponent from 2 through 512. The output columns give q, d, t, h and newly excluded classes. For q=5, the printed 0 marks that 10 has no unit order.
