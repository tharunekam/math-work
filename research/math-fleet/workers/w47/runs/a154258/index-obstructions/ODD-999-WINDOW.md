# An odd progression where every prime summand exceeds 99.9 percent of n

Set L_k=φ^(2k)/5. For every sufficiently large k≡3 (mod 10080), take every integer n in the explicit odd input progression in `odd-999-window.json` satisfying 2.61410823 L_k ≤ n ≤ 2.61541659 L_k. Then **every** prime summand in an A154258 witness for n satisfies p>0.999n. This union has positive lower asymptotic density; the fixed reduced seed additionally gives ≫L_k/log L_k genuine represented inputs per displayed window.

The exact quadratic-field verifier excludes all normalized shift locations in (0.00256025,2.61672496). Both endpoint inequalities have positive margins against the uniform Binet error. Every intersecting unbounded row and column was tested on every partner index modulo 10080. All 708 finite offset pairs that meet the band were excluded by the original modular data, without any extra assignments. A separate return cycle tests equality with individual sieving divisors, and direct gcd certifies coprimality of the fixed seed residual with the entire progression modulus.

Run `node verify-odd-999-window.mjs odd-999-window.json` to check the exact full strips, finite pairs, CRT classes, guard, and percentage. The lower-density and represented-input counts follow as in STRONG-PRIME-WINDOWS.md. This is a restriction on witnesses in complete windows of a single progression.
