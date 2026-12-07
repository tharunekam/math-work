# Explicit prime-certified agreement, up to one hundred digits at each end

The largest example has 1,241 digits. Its decimal factor encoding and the original integer share their first 100 and their last 100 digits. The original integer and its code differ. Smaller examples have k=1,3,6,12,25,50 in the same machine-readable file; every row includes both entire integer strings and the complete ascending prime factorization.

Run `python3 verify_boundary_examples.py` for independent verification, or `node make_boundary_examples.mjs` to regenerate the seven examples. The two large primes in each factorization have short, independently checkable primality certificates. For a claimed N, a known power F=3^e divides N−1 and exceeds sqrt(N). A supplied a satisfies a^(N−1)≡1 mod N and gcd(a^((N−1)/3)−1,N)=1. Every prime divisor q of N therefore gives a unit of order divisible by 3^v₃(N−1), since its order divides N−1 and does not divide (N−1)/3. Thus F divides q−1, which rules out q≤sqrt(N). The small seed primes are checked by trial division.

The construction realizes the exact two-boundary argument in `matching-decimal-boundaries.md`. The final prime is placed simultaneously in the required residue class modulo 10^k and a class 1 modulo a power of 3 large enough to certify primality. The penultimate prime has exponent 2 and every other prime has exponent 1.
