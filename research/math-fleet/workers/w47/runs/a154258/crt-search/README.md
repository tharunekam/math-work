# Searching individual even integers in difficult congruence classes

We tested 1,195,452 individual even integers between $10^{13}$ and $10^{16}$. Each belongs to one of 24 selected classes modulo 200,560,490,130. All had at least thirteen distinct odd prime residuals $p=n-F_s-F_t^2$ with valid indices and an odd Fibonacci term. The minimum of thirteen occurs at $n=7{,}030{,}701{,}693{,}521{,}078$. One witness uses $F_{14}=377$, $F_3=2$, and $p=7{,}030{,}701{,}693{,}520{,}697$.

| Inclusive range | Inputs tested | Minimum distinct prime residuals | One minimizing input |
|---|---:|---:|---:|
| $10^{13}$ to $10^{14}$ | 10,770 | 14 | 67,412,885,507,036 |
| $10^{14}+1$ to $10^{15}$ | 107,696 | 14 | 689,651,490,457,448 |
| $10^{15}+1$ to $10^{16}$ | 1,076,986 | 13 | 7,030,701,693,521,078 |

The selector chooses residues for the odd primes from 3 through 31. It favors assignments that remove many admissible shifts, with each choice conditioned on what the other primes already remove. Its 1,600 seeded restarts gave 192 distinct even classes. The exact sweep visited every integer in the stated windows belonging to the best 24 classes. Other congruence classes remain outside the sweep.

For even inputs the compatible shifts are exactly the odd values of $F_s+F_t^2$. The C++ verifier enumerates every distinct compatible shift through the window's upper endpoint, and ignores shifts too large for the current input. When a residual shares a prime with the wheel modulus, it can be prime only if equal to that wheel prime; all ten such cases are explicitly checked. All remaining primality checks use seven deterministic Miller–Rabin bases on unsigned 64-bit inputs. Montgomery multiplication is restricted here to inputs below $2^{63}$, which keeps its intermediate addition within the unsigned 128-bit range. Each input's counting stops only after reaching the current attained minimum, or after testing all of its eligible shifts. An input lowering that minimum is therefore fully counted.

Run `python3 reproduce.py` with a C++17 compiler supporting unsigned 128-bit integers to reproduce all three search logs. The stored classes are enough for this replay. Run `python3 select_classes.py` with NumPy to regenerate the classes, and `python3 review.py` with SymPy to independently regenerate `review.json`. The latter enumerates Fibonacci index pairs at each of the 26 successive minimum records, tests primality independently, and checks all three input counts by direct arithmetic. The review includes a complete list of prime-and-index witnesses at each window minimum.

This numerical search supplies no proof or disproof for the open universal statement.
