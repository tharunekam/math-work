# Wheel multiples through 10¹³

Every wheel multiple n=360360·t in 97368<n≤10¹³ has a positive shifted predecessor with τ(n−k)>k+2. The arithmetic replay covers all 27750027 multipliers. Formal verification is tracked separately.

| Endpoint interval (left open, right closed) | Inclusive t interval | Wheel multiples | Prime rules | Survivors with p≤997 |
|---|---:|---:|---:|---:|
| 97368–1000000 | 1–2 | 2 | 2 | 0 |
| 1000000–10000000 | 3–27 | 25 | 4 | 0 |
| 10000000–100000000 | 28–277 | 250 | 6 | 0 |
| 100000000–1000000000 | 278–2775 | 2498 | 13 | 0 |
| 1000000000–10000000000 | 2776–27750 | 24975 | 30 | 0 |
| 10000000000–100000000000 | 27751–277500 | 249750 | 55 | 0 |
| 100000000000–1000000000000 | 277501–2775002 | 2497502 | 106 | 6 |
| 1000000000000–10000000000000 | 2775003–27750027 | 24975025 | 230 | 96 |

For each stage with first multiplier s, a row for p and k applies only if p is prime, gcd(p,360360)=1, and (kp)²+k<360360s. Every listed shift divides the wheel, and every row independently checks 360360r≡k (mod p). When t≡r, kp divides n−k. Since (kp)²<n−k, the divisors of kp and their complements furnish 4τ(k)>k+2 distinct divisors of n−k.

The prime-997 sieve left 102 endpoints in the last two bands. The packet gives one admissible larger prime and shift per endpoint; 75 distinct supplemental primes suffice in the final band. Only three endpoints needed a prime larger than 16381 under the stage-start bound.

| t | k | p |
|---:|---:|---:|
| 7691684 | 10 | 18973 |
| 9757108 | 9 | 31891 |
| 21079904 | 4 | 54829 |

To reproduce, run `python3 scan.py` and then `python3 replay.py`. The first pass marks multiplier residues in a byte array. The second pass independently computes residues as (360360/k)⁻¹ modulo p and checks periodic integer masks in 430 blocks, each spanning at most 65536 multipliers. It also checks the wheel margins and primality by trial division. The packet SHA-256 is `985fc2ad1d07dbff4568feaa3153a874dcd3ce51ccc01fb1e4635411d77dbd41`.
