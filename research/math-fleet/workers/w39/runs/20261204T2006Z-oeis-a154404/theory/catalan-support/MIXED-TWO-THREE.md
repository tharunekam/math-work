# A precise obstruction to prescribing both Catalan residues at 2 and 3

For every positive index \(t\),
\[
 C_t\equiv5\pmod 6
 \quad\Longleftrightarrow\quad
 t=2^k-1\ \text{for some }k\ge1\text{ such that }2^k
 \text{ has only digits }0,1\text{ in base }3.
\]

Indeed \(C_t\) is odd exactly at \(t=2^k-1\). For such \(t\), the denominator \(t+1=2^k\) is invertible modulo 3. Kummer's criterion says that \(3\nmid C_t\) exactly when \(t\) has only 0/1 ternary digits. Whenever that happens Lucas's formula gives \(B_t\equiv(-1)^{s_3(t)}\pmod3\) for \(B_t=\binom{2t}{t}\), where \(s_3(t)\) is the sum of the ternary digits. Since \(3\equiv1\bmod2\) and \(t\) is odd, \(s_3(t)\) is odd. Therefore \(C_t\equiv(-1)^{k+1}\pmod3\).

In particular \(C_t\equiv2\bmod3\) forces even \(k\). For even \(k\), \(2^k\equiv1\bmod3\), and the ternary expansion of \(t\) has units digit 0. Adding 1 changes this to 1 without a carry. Thus \(t\) avoids digit 2 precisely when \(2^k\) does. Conversely any \(2^k\) omitting digit 2 must have even \(k\), since odd exponents give units digit 2. This proves both implications. For example \(t=3\) and \(255\) correspond to \(2^2=4=(11)_3\) and \(2^8=256=(100111)_3\), respectively.

Suppose a proposed simultaneous extension could prescribe \(C_t\equiv1\bmod2,\ C_t\equiv2\bmod3\) and \(C_t\equiv0\bmod r\) for every prime in an arbitrary finite exterior set. It would give infinitely many distinct such \(t\): given any finite list of indices, choose a new exterior prime exceeding their Catalan numbers. The displayed equivalence would then yield infinitely many powers of 2 with no ternary digit 2. This contradicts the conclusion of the **conjecture** of Erdős; the conjecture is not used as a theorem. In particular an unrestricted prescribed-residue analogue of the singleton-support result is at least this hard. Saye's primary finite verification establishes the ordinary digit conjecture for \(k\le2\cdot3^{45}\).

Merely requiring a nonzero residue modulo 3 is weaker. The odd-\(k\) branch \(C_t\equiv1\bmod3\) remains, where \(2^k\) has units digit 2 and all higher ternary digits 0/1. Nothing here rules out that branch, disproves the unspecified support theorem, or decides whether a fixed Fibonacci–Catalan wheel exists.

References:

- J. C. Lagarias, *Ternary expansions of powers of 2*, J. Lond. Math. Soc. 79 (2009), 562–588. https://arxiv.org/abs/math/0512006
- R. I. Saye, *On Two Conjectures Concerning the Ternary Digits of Powers of Two*, J. Integer Sequences 25 (2022). https://cs.uwaterloo.ca/journals/JIS/VOL25/Saye/saye3.html
