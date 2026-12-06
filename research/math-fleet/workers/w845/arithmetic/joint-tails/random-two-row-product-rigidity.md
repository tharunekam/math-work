# Almost-sure uniqueness for two signed partition factors

Let \(u\ne v\) be positive integers and \(\ell=\operatorname{lcm}(u,v)\). Let \(A=\sum_{j\ge0}a_jx^{uj}\) and \(B=\sum_{j\ge0}b_jx^{vj}\), where the constants are 1 and the other signs are independent fair signs. Almost surely the product \(AB\) uniquely determines its two factors among signed series at these respective weights with normalized constants.

Put \(Q=\lfloor H/\ell\rfloor-1\). The probability that a second factorization through weighted degree \(H\) first differs at degree \(r\ell\) is at most
\[
    2(23/32)^{\,r\lfloor(Q-r)/(2r)\rfloor}\qquad(1\le r\le Q).
\]
One may sum this bound over the possible locations of an early first difference.

## The common unit

For a second pair \(A',B'\), the common unit \(U=A'/A=B/B'\) belongs both to the integer series in \(x^u\) and to those in \(x^v\). Thus it is a series in \(T=x^\ell\). This holds coefficientwise through a finite cutoff too. It is 1 modulo 2. Its first nonconstant coefficient, at index \(r\), is \(+2\) or \(-2\) by the first changed sign equation. The corresponding coefficient of \(U^{-1}\) has opposite sign.

Split \(A\) into \(\ell/u\) residue classes and \(B\) into \(\ell/v\). The lane count is at least three. Divide each lane and its prospective alternate by its original leading sign, which equals its alternate leading sign. Conditional on these leading signs, the remaining input bits of all lanes are independent fair signs. Choose any three lanes. The alternate in a lane equals its input multiplied by \(U\) or \(U^{-1}\). Each lane is available at least through index \(Q\).

If the preceding coefficients of \(U\) are known, write its next coefficient as \(2t\). The next coefficient of its inverse is \(-2t\) plus a known even integer. A new alternate sign therefore equals its fresh input sign plus a known even integer plus or minus \(2t\). Over the fresh input sign, the probability that this is a sign is \(f(t-b)\) for some integer \(b\), where \(f(0)=1\), \(f(-1)=f(1)=1/2\), and all other values vanish. When \(t=b\), the input sign stays free. At the two neighboring values it is forced.

## A block of twice the first-change lag

Condition on all input bits through an index \(N\ge r\) and on one admissible unit prefix with first change at \(r\). Its expected number of admissible extensions over the next \(2r\) sites is at most \((23/32)^r\). It suffices to impose the three chosen lanes.

Fix a possible string of first-half unit parameters \(t_n=[T^n]U/2\), keeping all new original signs unexposed. In a first-half equation at \(n\), the only original input used beyond the old history is the single fresh sign at \(n\). Coefficients at positive lags below \(r\) vanish and \(n-r\le N\). Thus the three first-half baselines \(b_i(n)\) depend only on the old input bits and on preceding unit parameters. For the chosen \(t_n\), a lane with \(b_i(n)=t_n\) has a free first sign. A lane with \(|b_i(n)-t_n|=1\) has a forced first sign with probability \(1/2\). All other values fail.

Pair \(n\) with \(n+r\) and process the pairs in increasing order. At the second site \(t'=[T^{n+r}]U/2\) is common to the lanes. The paired first input enters with coefficient \(+2\) or \(-2\), and all other noncurrent inputs have index below \(n\). After averaging over that first input and the new second input, a free lane contributes a translate of \(h(k)=(f(k-1)+f(k+1))/2\). A forced lane contributes a translate of \(f/2\), including the cost of its first constraint. The translates may depend on previously exposed bits and previously chosen second-half parameters. Summing over \(t'\) counts all possible next unit coefficients. The bounds below are uniform in the translates.

| Number of free first signs | Bound for the summed pair |
| --- | --- |
| 3 | \(\sum h^3=13/32\), by Hölder's inequality |
| 2 | \(\tfrac12(\sup h)^2\sum f=1/4\) |
| 1 | \(\tfrac14(\sup h)\sum f^2=3/16\), by Cauchy–Schwarz |
| 0 | \(\tfrac18\sum f^3=5/32\), by Hölder's inequality |

Here \(\sup h=1/2\), \(\sum f=2\), \(\sum f^2=3/2\) and \(\sum f^3=5/4\). If the three first baselines agree, the central \(t_n\) leaves all three signs free and its two neighboring values force all three. The bounds sum to \(13/32+2(5/32)=23/32\). If the baselines differ, at most two integer \(t_n\)'s lie within one of all three baselines, each with at least one forced sign. Their total is at most \(1/2\). For each fixed first-half string the uniform second-half bounds can be iterated in pair order. Summing backwards over the first-half parameter tree now gives \((23/32)^r\).

Starting at \(N=r\) with at most two possible leading signs proves the finite estimate by iteration and the first moment inequality. Letting \(H\) tend to infinity for each \(r\), then taking a countable union, proves the assertion.

This independent-input theorem bounds a mechanism for changing two rows while preserving the product. Signs selected for a flat nine-row product have a different conditional law. The unrestricted existence problem remains open.
