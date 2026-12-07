# Fixed ratios of two positive square roots

Let \(r>1\) be rational. Use the smaller positive integral input \(x\) itself as parameter. Suppose \(a,b,c,u\in\mathbf Q(x)\) take integral values with \(0<a<b<c\), \(x<u\), and both \(F(x)\) and \(F(u)=r^2F(x)\) are squares on infinitely many positive integers \(x\). Here \(F(z)=(1+az)(1+bz)(1+cz)\) uses the same specialized coefficients at the two inputs.

The ratio must be a rational cube \(r=(s/t)^3\) in lowest terms. Put \(p=s^2,\ q=t^2\). Necessarily
\[
 a\text{ is constant},\quad b,c\text{ are both nonconstant},\quad qu=px+d,\quad 3ad=p-q .
\]
In particular \(3\nmid st\). For each \(r\) there is an effective test for the existence of a recurring rational formula, using at most six unordered normalized polynomial candidates. Every reduced \(1\le t<s\le21\) gives a negative answer. This is a theorem about recurrence in the smaller input; single positive specializations can still have such a ratio.

## Affine reduction

A rational function integral on an infinite set of positive integers is a polynomial over \(\mathbf Q\). Divide off the polynomial quotient and clear its fixed denominators. The resulting proper remainder tends to zero while taking integer values after the same clearing on this infinite set. It vanishes identically.

Write \(\alpha=r^{2/3}\). The factor ratios give \(u=\alpha x+O_r(1)\), since each shift \(1/a,1/b,1/c\) is in \((0,1]\). Thus \(u=\alpha x+\delta\) identically and \(\alpha\in\mathbf Q\), proving the cube assertion. More precisely \(0<\delta<(\alpha-1)/a\), by comparing \((u+1/k)/(x+1/k)\) with its largest and smallest values at \(k=a,c\). Hence \(a\) is a positive constant, \(d=q\delta\) a positive integer and \(ad<p-q\).

The function \(G(w)=\big(\prod_k(w+1/k)\big)^{1/3}\) has the uniform expansion \(G(w)=w+\sum_k1/(3k)+O(1/w)\) for \(w\ge1\) and \(k=a,b,c\ge1\). Apply \(G(u)=\alpha G(x)\) on the given sequence. Each nonconstant positive coefficient tends to infinity. It follows that \(3\delta/(\alpha-1)\) is exactly the sum of the reciprocals of the **constant** coefficients. Three constants are impossible since the three distinct roots of their cubic would then be permuted by the affine dilation \(z\mapsto\alpha z+\delta\); even the distance of the extreme roots would grow by \(\alpha\).

## Two constant coefficients cannot recur

If the second constant is \(b=a\beta\), with \(\beta>1\), write \(z=ax,\ v=au=\alpha z+\gamma,\ \gamma=(\alpha-1)(1+1/\beta)/3\). (If just one of \(b,c\) remains bounded, it is the second by eventual ordering.) Put \(H(z)=(1+z)(1+\beta z)\). The remaining coefficient divided by \(a\) is the rational quotient
\[
 [\alpha^3 H(z)-H(v)]/[vH(v)-\alpha^3 zH(z)] .
\]
Its denominator is linear with nonzero linear coefficient \(\alpha(\alpha^2-1)(\beta^2-\beta+1)/(3\beta)\). Polynomial divisibility gives a common root of both expressions. At that point \(z,v\in\{-1,-1/\beta\}\), since \(H(v)=\alpha^3 H(z)\) and \((v-z)H(v)=0\). The four assignments give respectively an inadmissible \(\beta=1/2\), an inadmissible \(\beta=(\alpha+2)/(2\alpha+1)<1\), \(\beta=(2\alpha+1)/(\alpha+2)\), or \(\beta=2\).

For \(\beta=(2\alpha+1)/(\alpha+2)\), integrality of \(ad=q\gamma\) requires \(2p+q\mid p^2-q^2\), hence \(2p+q\mid3q^2\). Its odd part is coprime to \(q\), so divides 3. For odd \(q\) this contradicts \(2p+q>3\). For even \(q=t^2\), which is divisible by 4, the two-adic valuation of \(2p+q\) is one and \(2p+q>6\).

For \(\beta=2\), one has \(2ad=p-q\), making \(p,q\) odd. Set \(h=(p+q)/2,\ T=2ax+1\). Direct substitution gives
\[
 c=2a+apT/h,\qquad F(x)=T^2(T+1)(pT+q)/(4h).
\]
Since \(a\mid(p-q)/2\), one has \(\gcd(ap,h)=1\). Thus \(h\mid T\), and \((T+1)(pT+q)\) is coprime to \(h\). The square test forces \(h\) square. Then there is an integer \(W\) with \(W^2=(T+1)(pT+q)\), and
\[
 (2pT+p+q-2sW)(2pT+p+q+2sW)=(p-q)^2 .
\]
This gives only finitely many integral \(T\). Consequently exactly one coefficient is constant, giving \(3ad=p-q\) as asserted. Since \(s,t\) are coprime, \(3\mid(p-q)\) forces both to be prime to 3.

## Six allocations and an effective recurrence test

For any candidate \(a,d\), first work with \(F_0=1+au,\ G_0=\alpha^3(1+ax),\ L=F_0u^2-G_0x^2,\ B=G_0x-F_0u\). The scaling identity is equivalent to
\[
 (Lb-B)(Lc-B)= F_0G_0(u-x)^2.
\]
The coefficient of \(x\) in \(L\) is \(\alpha\delta(2+3a\delta)>0\), so \(L\) is nonconstant. If \(L=B=0\) then \(F_0u=G_0x\) and \(F_0u(u-x)=0\). The possibilities force \(\delta=0,-1/a,(\alpha-1)/a,\alpha/a\), outside the interval. Thus \(\gcd(L,B)=1\). The right side has three distinct rational linear factors with multiplicities \(1,1,2\). Up to interchanging \(b,c\), assign the first factor to the second side and allocate the other two in six ways. The condition \(Lb-B\equiv-B\bmod L\) fixes the rational scalar of the chosen divisor uniquely if it exists. Divide the complementary factor and check both coefficients directly. Upon scaling \(z=ax,\ v=au\), the gap \(a\delta=(\alpha-1)/3\) is fixed independently of \(a\), so the same six normalized candidates apply to all positive divisors \(a\) of \((p-q)/3\).

For each candidate remove polynomial squares from \(F(x)\), retaining its rational constant square class. Squarefree degree at least three leaves finitely many integral \(x\) by Siegel's theorem after clearing the fixed denominators. In degrees zero and one elementary congruences decide recurrence. In degree two, completing the square gives a generalized Pell equation with fixed congruences. If the positive quadratic leading coefficient is a rational square after extraction of polynomial squares, the difference of squares reduces to constant-factor enumeration. Otherwise a real nonsplit norm equation has finitely many seed classes and a periodic unit action on the fixed residue moduli. A negative leading coefficient gives no unbounded positive square values. These determine which classes give infinitely many positive \(x\). The coefficient-integrality conditions and primitive condition are periodic, the latter because \(a\) is fixed. This gives an effective yes/no procedure for infinite recurrence without requiring effective Siegel bounds.

The accompanying wider control tests every \(a,d\) satisfying \(ad<p-q\), before imposing the stronger mean equality. Across the 139 ratios with \(s\le21\) it tests 117,234 configurations and 703,404 allocations. The 447 surviving two-constant identities all have \(\beta=2\). In the 1,980 remaining eventually positive candidates the squarefree degrees \(3,4,5,6,7\) have frequencies \(330,330,330,660,330\), respectively. Every candidate was substituted back into the original polynomial scaling identity. [Exact polynomial replay](verify-fixed-cubic-ordinate-ratios.mjs) · [Per-ratio evidence](fixed-cubic-ordinate-ratios.json) · [Eight-to-one arithmetic](OrdinateRatioEight.md)
