# Local support and complete progressions with disjoint residual factorizations

Fix a modulus \(Q\) divisible by 2 and a residue \(r\pmod Q\). This also describes an original modulus with a separately specified compatible parity by taking the least common multiple with two. Let \(H\) consist of the actual \(F_s+F_t^2\) with \(s,t\ge2\) and at least one Fibonacci value odd. The relevant shifts satisfy \(h\not\equiv r\pmod2\). A supported class is one admitting such a shift \(h_0\) with \(\gcd(r-h_0,Q)=1\), with the gcd interpreted on integers.

The following statements are equivalent.

1. The class is supported.
2. For each positive \(k\), there are \(k\) distinct fixed shifts \(h_1,\ldots,h_k\) of the prescribed parity and a complete arithmetic subprogression of \(r\pmod Q\) on which all sufficiently large inputs \(n\) have positive odd residuals \(n-h_i\) that are pairwise coprime.
3. There is an input in the class with more than \(\omega(Q_{\rm odd})\) positive odd pairwise coprime genuine residuals.

For (1) ⇒ (2), fix actual indices of the seed \(h_0\). Put \(M=\operatorname{lcm}(Q,\prod_{p\le k}p)\). Fibonacci pairs \((F_j,F_{j+1})\) are periodic modulo \(M\), since their transition \((u,v)\mapsto(v,u+v)\) is invertible on a finite set. Translate the seed indices by growing positive multiples of a period. The resulting shifts \(h_i\) are strictly increasing, genuine, and all congruent to \(h_0\pmod M\). Both individual index sequences may be taken strictly increasing. All preserve the seed parity because \(2\mid M\).

For a prime \(p\), define \(B_p\) to be the residue classes occupied by *at least two* of these shifts. Such a set can be nonempty only if \(p\mid\prod_{i<j}(h_j-h_i)\). For every prime dividing \(Q\) the already prescribed residue \(r\) avoids \(B_p\). For primes \(p\le k\) outside \(Q\), the sole possible bad class is \(h_0\pmod p\). For \(p>k\) the set has at most \(\lfloor k/2\rfloor<p\) classes. For each of the finitely many relevant primes outside \(Q\), choose any allowed residue and use the Chinese remainder theorem to combine these choices with the original class modulo \(Q\). If a prime divided two of the resulting residuals, its residue would lie in its excluded set. Positivity and the lower bound three follow on deleting a finite initial segment of the progression.

Equivalently, for this fixed tuple the exact relative density among inputs of the given class is \(\prod_{p\nmid Q,\, B_p\ne\varnothing}(1-|B_p|/p)>0\). This density concerns the simultaneous disjointness of the whole prime-factor sets. The proof ensures the stronger structural claim that a whole subprogression has the property.

For (2) ⇒ (3), take \(k=1+\omega(Q_{\rm odd})\). If (1) fails, every genuine residual of opposite shift parity has a prime divisor in common with \(Q\). Since the residual is odd, this divisor is one of the odd primes of \(Q\). Pairwise-coprime residuals require different divisors, proving the contrapositive of (3) ⇒ (1). All of these implications hold for fixed finite moduli irrespective of the universal Sun conjecture.
