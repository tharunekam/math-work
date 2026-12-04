# Exclusion of the entire cubic plateau family

Consider the decimal plateau with centered input numerator \(R=r_0+r_1X+r_3X^3=\pm(2P+3)\), \(r_0>0\), \(r_1r_3\ne0\), and integral quadratic output index \(S=s_0+s_1X+s_2X^2\), normalized by \(s_0\ge0\). The group identities give \(s_1,s_2>0\). The [decimal-scale theorem](decimal-scale-normalization.md) reduces \(|r_3|\) to \(2,4,8\) times \(10^j\) for \(0\le j<3\), without affecting \(s_0\). All higher leading shifts are covered by this descent.

For each internal group, its signed integer \(E_i=-[X^i]R^2/8\) and its unsigned word \(B_i=5[X^i](S^2+S)\) have the same number of trailing decimal zeroes and the same set of primes attaining the least of their 2- and 5-adic valuations. This follows from the first nonzero digit up to sign modulo ten. In particular, strict *or joint* least valuation at \(p\in\{2,5\}\) transfers from one group to the other.

The [coefficient filters](polynomial-coefficient-filters.md) give \(4\mid r_1,r_3\), \(5\mid r_1\), and \(5\mid r_0\) if \(5\nmid r_3\). Write \(R=r_0+4C\), so \(C_0=0\). At all internal indices \(1\le i\le4\), \(E_i\equiv C_i\pmod2\) by expanding \(R^2\). A signed and its unsigned word have equal parity. Therefore \(S^2+S\equiv C\pmod2\) on these four coefficients. At degree four this gives \(s_2\) even; degree two then gives \(s_1\) even. Degrees one and three imply \(8\mid r_1,r_3\), whence \(40\mid r_1\). The primitive possibilities for \(|r_3|\) are now \(8,40,80,200,400,800\).

In every case \(B_3=10s_1s_2\) has 2-adic valuation at least three. Compare it to \(E_3=-r_0r_3/4\), and use \(B_4=5s_2^2\), \(E_4=-r_1r_3/4\).

* For \(|r_3|=8,40,200\), \(v_2(E_3)=1\) and \(v_5(E_3)\ge1\); in the first case use \(5\mid r_0\). Thus \(v_2(B_3)=1\), a contradiction.
* For \(|r_3|=400\), \(v_2(E_3)=2\le v_5(E_3)\), again impossible.
* For \(|r_3|=80\), the same 2-adic contradiction holds if \(5\mid r_0\). Otherwise \(v_5(E_3)=1<v_2(E_3)\), so \(5\nmid s_2\). But \(100\mid E_4\) gives \(100\mid 5s_2^2\), which requires \(5\mid s_2\).
* For \(|r_3|=800\), \(1000\mid E_4\) gives \(4\mid s_2\) and \(5\mid s_2\). Hence \(v_2(B_3)\ge4\). Because \(v_2(E_3)=3\) and \(v_5(E_3)\ge2\), its 5-adic valuation must equal two, and \(v_5(B_3)=2\). Therefore \(5\nmid s_1\). Now \(100\mid E_2=-r_1^2/8\) gives \(100\mid B_2=5(s_1^2+(2s_0+1)s_2)\). This instead implies \(5\mid s_1\).

Thus no genuine cubic plateau identity exists, regardless of the terminal index, signs, or coefficient sizes. Combining this with the [two-exponent support reduction](../pell/two-exponent-cubic.md) excludes all its denominator-three plateau inputs \(P=aX^v+bX^u+c\) with \(v>u>0\) and \(ab\ne0\), including an arbitrary infinite set of successful powers subject to the prior square rigidity theorem. Neither result settles the registered OEIS root.

Separately, the [finite terminal search](cubic_terminal_frontier.py) checked 50,000,000 positive odd \(r_0\le100,000,000\) and found 60 terminal rows with 57 different indices. Its normalized three-shift construction tested 112,490 divisor pairs, obtaining 728 surviving unsigned paths and no signed identity. It covers every terminal output index \(0\le s_0\le15,811,387\) because \(r_0^2\le9+40s_0(s_0+1)\). This exact [finite receipt](cubic-terminal-100m.json) is independent of the six-case conclusion above. There was no Lean or official checker run.
