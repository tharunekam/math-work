# Independent audit of the uniform dyadic modular lemma and corrected bridge

Both stated results hold in the scopes below. The fixed-base uniform family and the bounded polynomial bridge are separate investigations. Neither proves infinitude for A087597.

## Uniform slope \(2/3\)

For \(X=10^L\), \(L\ge2\), and \(F=\sum_{i=0}^{k} X^{2^i}\), the index \(2F/3\) is integral when \(k\equiv2\bmod3\). Its triangular number is \((2F^2+3F)/9\). The numerator coefficients, in descending row order, are 2 at the top, then \(i\) copies of 4 followed by 5 in each row \(i=k,\ldots,1\), then the lone 3. The cross terms have two distinct binary bits and the diagonal terms merge with the next linear term. At least one zero decimal digit separates these numerator digits, including at \(L=2\).

At an internal numerator digit \(A\), the preceding long-division remainder \(r\) produces quotient digit \(r+w\), with \(w=\lfloor(r+A)/9\rfloor\) and next remainder \(r'=r+A-9w\). The neighboring quotient digits are \(r,r'\). The coefficient in \(10D\) is \(10w+|A-10w|\). The leading 2 initiates the first equal-digit run. Integrality and the trailing zero block give the required final seam. With \(X\equiv1\bmod p^2\), the resulting \(10D\) reduces to the sum \(S\) of the internal coefficients.

The remainder before row \(i\) is the negative of its and all lower rows' remaining mass modulo nine, namely \(-2i(i+1)-5i-3\bmod9\). Increasing \(i\) by nine restores that starting remainder. Nine additional 4s then make four wraps, contributing \(5\cdot4+4\cdot16=84\) and restoring the terminal remainder. For positive rows the terminal 5 consequently has the same contribution. The original row zero is handled in the initial totals. The stated three initial values and first nine-step increments, with second increment difference \(9\cdot84=756\), give exactly the claimed quadratic in \(h\) for \(k=9h+3u+2\). I independently formed sparse numerator coefficients by direct polynomial multiplication and checked all 97 permitted \(k\) from 2 through 290. Nine direct decimal computations for \(k=2,5,8\) and \(L=2,3,6\) also reproduced \(10D\) as an integer before modular reduction.

If \(D\) is triangular then \(5y^2=40D+5\). Modulo \(p^2\), write \(4S+5=ah^2+bh+c\), with \(a=1512\) and \(\Delta=b^2-4ac\). Below the Euler column is \((5a)^{(p-1)/2}\bmod p\). I checked primality by trial division, factored each stated order \(N\), and checked \(10^N\equiv1\bmod p^2\). The last column lists the residues \(10^{N/q}\bmod p^2\) for the distinct prime divisors \(q\) of \(N\); none equals one.

| \(u\) | \(p\) | \(\Delta\) | \(\Delta/p\bmod p\) | Euler | \(N\) | \(q\) | Residues at \(N/q\) |
|---:|---:|---:|---:|---:|---:|:---|:---|
| 0 | 17 | −104720 | 11 | 16 | 272 | 2,17 | 288,137 |
| 1 | 647 | −72464 | 535 | 646 | 417962 | 2,17,19,647 | 418608,135778,341903,247155 |
| 2 | 359 | −40208 | 247 | 358 | 64261 | 179,359 | 119198,83289 |

The congruence is \((2ah+b)^2-20ay^2\equiv\Delta\bmod p^2\). The nonsquare \(20a=4(5a)\bmod p\) forces \(p\mid(2ah+b)\) and \(p\mid y\), contradicting the nonzero tabulated quotient \(\Delta/p\bmod p\). Thus the indicated order for each branch suffices, and their least common multiple excludes every eligible \(k\) for those \(L\). This leaves other lengths unrestricted by this joint test.

## Bridge

Here \(R=r_0+r_1X+r_2X^2+r_3X^3+r_4X^4+4X^8\) has all four interior coefficients nonzero multiples of 20. The output index has degree six and \(s_6=2\). The four high unsigned groups are \(20,\ 20s_5,\ 5(s_5^2+4s_4),\ 10(2s_3+s_4s_5)\), recovering \(r_4,r_3,r_2,r_1\) as the negatives of their signed groups. Their initial top digit is 2. The scan covers \(1\le s_5\le40,\ |s_4|,|s_3|\le40\). The 54 positive-magnitude terminal rows with \(0<|r_0|\le10^7\) agree as a set with the earlier independently replayed \(10^8\) terminal receipt restricted to that cutoff. The cache stores \((s_0,|r_0|,d_0,a_0)\), with \(d_0\) the group-zero exit and \(a_0\) the units digit. The corrected reader uses these in their proper roles and tries both signs. It checks the index congruence and solves groups one and two for \(s_1,s_2\) with exact division. Neither is independently truncated.

I repeated the full bound-40 enumeration with a separate implementation that imported neither digit routine. For high groups I walked each unsigned word directly from its most significant digit and enumerated predecessor digits. For the forward direction, given signed word \(E\) and current digit \(d\), the future digits read low-to-high are the 10-adic expansion of \(-(E+d)/9\), since the signed jump sum telescopes to minus nine times the future-digit integer minus \(d\). Modulo \(10^H\) this is \(((10^H-1)/9)(E+d)\). I took \(H\) two digits beyond the decimal length of \(|E|\), extracted successive digits and their absolute differences, and checked all 54 terminal words separately. The tail stabilizes by this precision because the signed recurrence \(E'=(E-\delta)/10\), \(|\delta|\le9\), reaches magnitude at most one after the initial digit length, then vanishes in at most two further steps. For middle groups I used direct polynomial coefficient convolution through degrees 3–8 and kept the high and low seam endpoints.

This independent run exited zero and recovered 227,319 high states, 371,371 high/terminal combinations after the two low equations, six after group three, and zero after group four. The final hit list is empty. The middle count can exceed the high count because it includes choices of terminal. The earlier bound-32 output predates the cache correction and was not used. The bridge establishes this finite coefficient scope only; it does not establish a universal degree-eight obstruction or exclude irregular fixed-base successes. No formal checker ran.

| Frozen source or result | SHA-256 |
|---|---|
| [Uniform argument](../dyadic-positive-v2/uniform-c2.md) | b00b16115923a754d421ffab67222bc42b2b275ee2339a1cb87aa486d210571a |
| [Corrected bridge](../dyadic-positive-v2/bridge.py) | 8945c7ba6d47a94d7e921ddbd4587e7f5bc04e485cbc92e22a6bafc5fe4c7257 |
| [Bound-40 receipt](../dyadic-positive-v2/bridge-bound40.json) | e6e5ca8efdcaa91d13735a203c8f31bf005c4f4d952c59e27a0c94cc271c0fdc |
| [Terminal cache](../fresh-positive/quintic-terminal-cache.json) | 1f1f6e5f7bfdaa0d76ec7ed92ab890bc010da738f62dde9bf6705d14ac89a451 |
| [Earlier terminal receipt](../fresh-positive/cubic-terminal-100m.json) | aae592a997476f2a73d8dadf087288367393fcb464b90ea53664380ba77fcab2 |
| [Signed-word reader](../pell/inverse_cubic.py) | a919930e679fafe4ac7080a92043946160f2839c74d72e268c5dc65acbd5a8e8 |
| [Unsigned-word generator](../pell/inverse_output.py) | a8bc3dec4afacbd81aab963d7f8b60f4049f27733a92b2962381982dfd14ff69 |
