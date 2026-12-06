# A finite Thue reduction for the linear input and input 40

The overlap between $x=3600b+120$ and $x=40$ reduces to $q=40b+1$, $108q^2-107z^2=1$, $u^2=720q+241$. The only nonnegative integral parameter in the overlap is $b=0$. The reduction below gives 64 quartic Thue equations. A height bound and an independently replayable index sieve settle all 64 simultaneously. The GP program provides an alternative independent check.

In the ring of integers of $\mathbb Q(\sqrt{-107})$ put $\alpha=(1+z\sqrt{-107})/2$. Here $z$ is odd and the norm is $27q^2$. The conjugate principal ideals are coprime since their sum contains 1. The reduced positive primitive forms of discriminant $-107$ are $(1,1,27),(3,1,9),(3,-1,9)$, so the class group has order three. The ideal of $\pi=(1+\sqrt{-107})/2$ is a prime cube above 3. Choose $\pi$ or its conjugate to match $\alpha$. Dividing ideals gives an integral square ideal whose class has order dividing two. It is principal, hence $\alpha=\pm\pi\beta^2$ up to conjugation, where $\beta=(a+d\sqrt{-107})/2$. Then $q=(a^2+107d^2)/4$. Its trace gives $a^2-214ad-107d^2=\pm4$. The negative sign is impossible modulo 3 because the left side is $(a+d)^2$ there. Consequently
$$(2u)^2=961a^2-51574ad+51253d^2.$$

If $d=0$ one gets $q=1$. Otherwise write $(2u-31a)/d=p/s$ in lowest terms with $s>0$. Let $A=51253s^2-p^2$ and $B=2s(31p+25787s)$. Then $(a,d)=k(A,B)/h$ with $h=\gcd(A,B)>0$ and $|k|=1$ or 2. This follows from the common direction and the trace form equal to 4. The identity
$$31^2A+(31p-25787s)(31p+25787s)=-615715236s^2$$
bounds the odd part of $h$ by $3^3\cdot107\cdot53281$ since any prime of $h$ is coprime to $s$ except possibly 2, which is also excluded if $s$ is even. If both $p,s$ are odd then $A=4\bmod8$, whereas opposite parity gives $A$ odd. Thus the 2-part of $h$ is 1 or 4.

The quartic $F=A^2-214AB-107B^2$ must equal $(2h/k)^2$. At $s=1$ it is
$$p^4+13268p^3+10523022p^2-1364308636p-847650975431.$$
It is irreducible. Over $\mathbb Q(\sqrt{321})$ its two quadratic factors correspond to $A-(107\pm6\sqrt{321})B$. Their discriminants divided by four are $154080(108\pm6\sqrt{321})$, of nonsquare rational norm. The 64 positive square targets appear in h-linear-thue.gp. To lift a primitive pair with $s>0$, recompute $A,B,h$ above, try $k=\pm1,\pm2$, and verify $a^2-214ad-107d^2=4$, $(2u-31a)s=pd$, $u^2=720q+241$, $108q^2-107z^2=1$, and $q=40b+1$.

## Global height and index sieve

Take $J=\max(|p|,s,1)$. The coefficients of the irreducible quartic have absolute value below $H=10^{12}$, and all 64 nonzero targets are below $B=2\cdot10^{18}$. For degree four, the Bugeaud–Győry bound is
$$\log J<3^{39}4^{90}H^6(\log H)^7\log B<10^{159}.$$
The input to the bound is an integral solution to an irreducible binary Thue equation. [Theorem 14](https://matwbn.icm.edu.pl/ksiazki/aa/aa91/aa9125.pdf#page=15)

Put $\gamma=215+12\sqrt{321}$. Every $q$ corresponds to $(18+\sqrt{321})\gamma^n$ with rational part $18q$. This follows by balancing a totally positive norm-three element under $\gamma$ as in HQuadratic.md. The rational parts divided by 18 satisfy $q_0=1,q_1=429,q_{n+2}=430q_{n+1}-q_n$. Modulo 40 the values repeat $1,29,29,1$. Also $q_n=q_{-1-n}$, using $(18-\sqrt{321})\gamma=18+\sqrt{321}$. We can therefore choose $n=4k$, allowing negative $k$. For $\gamma^{4k}=e+f\sqrt{321}$, the square condition is $u^2=720e+12840f+241$.

Since $|a|,|d|\le 110000J^2$ under the conic parametrization, $q=(a^2+107d^2)/4 <10^{12}J^4$. Also $36q\ge\gamma^{4|k|-1}$, since each of $18\pm\sqrt{321}$ exceeds $\gamma^{-1}$. Consequently $|k|<10^{161}$.

Every row of h-linear-sieve.json starts with a proved divisor $M$ of $k$. The verifier writes $k=Mj$. Each listed prime supplies a condition on $j$ modulo the row's $q$ (here $q$ is a residue period). It checks primality, recomputes $\gamma^{4M}$ directly in the quadratic finite algebra, verifies its indicated period by exponentiation, and intersects all allowed square classes. The gcd of every surviving index and the common period is the row's new factor. Every integer index, including negative indices, is represented by one of the residues. The 113 rows give a 182-digit divisor of $k$, using 631 prime conditions. This exceeds the height bound, hence $k=0$, $q=1$, and $b=0$. This parameter directly gives $u=\pm31,z=\pm1$. The proof covers every positive parameter independently of a native Thue enumeration.
