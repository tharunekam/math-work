# Total prime multiplicity of a fixed point

If the canonical ascending decimal factor encoding fixes $n\ge2$, then
\[
\Omega(n)\le8\omega(n)-1.
\]
Here $\omega$ counts distinct prime factors and $\Omega$ counts them with multiplicity. This controls the total of all exponents, strengthening the individual exponent bounds.

Write $k=\omega(n)$, $S=\Omega(n)-k$, and $D(a)=10^{\operatorname{digits}(a)}$. For a positive exponent put $\eta_p(a)=10p^{a-1}/D(a)$. The decimal comparison gives $\prod\eta_p(e_p)<B_k=15\cdot100^{k-1}$. Equivalently one may bound the encoded prefix by its value plus one after every extension. For a noninitial prime $p\ge3$, the exponent cost absorbs a binary power:
\[
D(a)2^{a-1}\le10p^{a-1}.
\]
For $a<10$ this is immediate. At $a=10$, $10\cdot2^9\le3^9$; the inequality $a2^{a-1}\le3^{a-1}$ then persists because $2(a+1)\le3a$. Together with $D(a)\le10a$ this proves the assertion. The initial prime has $p\ge2$ and only its decimal exponent width is lost. If its exponent is $a$, the exact prefix argument gives
\[
2^S < B_k D(a)/10 .
\]
Indeed the leading value plus one is at most $(p+1)D(a)$, with $2(p+1)\le3p$. Each later block contributes at most $100p^e/2^{e-1}$ to its decimal width. Multiply those inequalities and cancel the fixed integer against its encoding plus one.

As $a<8k$, at $k=1$ the width loss is at most one. At $2\le k\le10$ it is at most ten. We have $10B_2=15000<2^{14}$ and the bound propagates because $100<128$. At $k\ge11$ use $D(a)/10\le a<8k$. The base inequality is $88B_{11}=132000000000000000000000<151115727451828646838272=2^{77}$. Its inductive step is $100(k+1)\le128k$. Consequently $2^S<2^{7k}$, giving $S\le7k-1$.

There are joint bounds on high-prime multiplicities. Since $9(\operatorname{digits}(a)-1)\le a-1$, one has $(D(a)/10)^9\le10^{a-1}$. Thus $p^9\ge10r^9$ and $p\ge r$ imply $\eta_p(a)\ge r^{a-1}$. In particular
\[
\sum_{p\mid n,\ p\ge13}(e_p-1)\le 2k-1,
\qquad
\sum_{p\mid n,\ p\ge131}(e_p-1)\le k-1.
\]
The exact endpoint checks are $13^9=10604499373>10\cdot10^9$ and $131^9=11361656654439817571>10\cdot100^9$. Every omitted factor has $\eta\ge1$, and $B_k<100^k$.

The accompanying Lean source specializes the prefix inequality to the original registered encoding, with $S$ expressed by the canonical block list. Its pinned compilation is tracked separately. The high-prime inequalities above use ordinary integer arguments.
