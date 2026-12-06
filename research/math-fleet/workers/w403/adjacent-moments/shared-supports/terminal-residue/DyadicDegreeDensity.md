# A density-one congruence in power-of-two degrees

Fix an integer root order \(b\ge2\). In degree \(k=2^a\), let \(Q_{k,b}\) be the polynomial part of the monic \(b\)-th root of \(\prod_{i=1}^{bk}(X+i)\) at infinity. If \(3\nmid b\), then for all but at most \(17 A^{\log_3(9/4)}\) of the exponents \(2\le a\le A\),
\[
              Q_{2^a,b}(p)\equiv0\pmod3
              \qquad\text{for every integer }p .
\]
The coefficient and exponent are independent of \(b\), and \(\log_3(9/4)<0.739\). Each such exponent excludes \(Q_{2^a,b}(p)=2^j\) for every nonnegative integer \(j\). When \(3\mid b\), the preceding local-prime theorem excludes an integer value for every one of these degrees by its negative valuation. Thus every fixed root order has a power-of-two terminal comparison for a set of exponents of density one. The set may depend on \(b\).

Set \(m=2^{a-1}\) and choose \(s\in\{1,-1\}\) with \(s\equiv2mb\bmod3\). The ternary residue formula shows that all the residues vanish if
\[
      \binom{t}{m}\equiv\binom{t-1}{m}\equiv0\pmod3,
        \qquad t=(2m-s/b)/3\in\mathbb Z_3 .
\]
Here \(m\) is even, so the sign in that formula is one. [Residue formula](TerminalResidue.md) · [Local-prime valuation](../TerminalLocalPrimes.md)

Consider one upper argument \(h=t\) or \(h=t-1\). Write the ternary digits of \(m\) and \(h\) as \(m_j,h_j\). A nonzero binomial coefficient requires \(m_j\le h_j\) for every \(j\), by Lucas's theorem. Fix the unit digit \(m_0\), which determines \(s\), and a prefix through \(m_j\). Vary the next digit \(m_{j+1}\). Increasing it by one adds \(3^{j+1}\) to \(m\) and \(2\cdot3^j\) to \(h\), modulo the respective next powers of three. Thus \(h_j\) runs through all three residues, and precisely \(3-m_j\) next digits can satisfy the inequality at \(j\).

Assign the digits \(0,1,2\) weights \(45,36,20\). For a current digit \(r\) the total weight of its allowed next digits is at most the sum of the largest \(3-r\) weights. For \(r=0,1,2\), these bounds are \(101,81,45\), respectively, each at most \(9/4\) times the current weight. Starting from the two possible unit digits gives total initial weight \(56\). After \(L\) constraints, the total weight is at most \(56(9/4)^L\). Every remaining digit has weight at least \(20\), so at most \((56/20)(9/4)^L\) unit residue classes modulo \(3^{L+1}\) can satisfy these necessary conditions. Taking both upper arguments gives the bound \((28/5)(9/4)^L\).

The element \(2\) has order \(2\cdot3^L\bmod3^{L+1}\). Indeed \(4=1+3\), and the binomial expansion shows \(\nu_3(u^3-1)=\nu_3(u-1)+1\) for \(u\equiv1\bmod3\). Raising such a unit to a power coprime to three preserves \(\nu_3(u-1)\). The first positive even power of two congruent to one modulo \(3^{L+1}\) therefore has exponent \(2\cdot3^L\), and these powers enumerate all units.

Take the largest \(L\ge0\) with \(2\cdot3^L\le A\), for \(A\ge2\). The exponents in the interval in the theorem visit each unit class at most three times. Hence the number of exceptions is bounded by
\[
  \frac{84}{5}(9/4)^L\le 17 A^{\log_3(9/4)} .
\]
This counts exceptions in the **exponent** \(a\), including every \(a\) for which even one integer argument can give a nonzero ternary residue.

The finite replay examines eight transitions for twelve root orders. It checks 11,032 exact prefix branching counts, 33,096 individual digit continuations, both binomial upper arguments, and all eight unit-group periods. The proof supplies the uniform bound at arbitrary depth. [Verification program](verify-degree-density.cjs) · [Recorded output](degree-density-check.json)

W100 derived the uniform density estimate from the ternary congruence. W403 independently checked the digit branching. W100 and W403 independently obtained the displayed one-step weights and exponent.
