# Source and coefficient audit for OEIS A280430

Reviewed 2026-12-02. The sequence entry credits Nicole Anderson (2017) and attributes the proposed generating function to R. J. Mathar (2022-03-06). Michael De Vlieger’s 2017 Mathematica program in that entry resolves the grouping of the displayed sum. Its string length starts at 1. The OEIS coefficient index starts at 0. The entry’s length-5 example gives 19, the coefficient at index 4. [A280430](https://oeis.org/A280430)

Let \(j\) denote the coefficient index, \(t=j-1\), \(K=\lfloor 2j/3\rfloor\), and \(\alpha,\beta=(1\pm\sqrt5)/2\). In the source the coefficients of \(\alpha^k,\beta^k\) are \(A=t/(1+\beta^2)+2/(\beta-\alpha)\) and \(B=\beta^2t/(1+\beta^2)-2/(\beta-\alpha)\). They satisfy \(A+B=t\) and \(A\beta+B\alpha=2\), using \(\alpha\beta=-1\). It follows from the Fibonacci recurrence that \(\alpha^k=F_{k+1}-\beta F_k\) and \(\beta^k=F_{k+1}-\alpha F_k\). Thus the summand is \(tF_{k+1}-2F_k+2\). The checked file BinetBridge.lean proves this identification, including the endpoint \(j=0\) where \(t=-1\).

The two Fibonacci sums telescope, giving the registered formula
\[
a_j=(j-1)F_{K+3}-2F_{K+2}+2K+6.
\]

An independent calculation of the entire generating function starts with \(L=1-3y+y^2\) and \(H_c(y)=\sum_{m\ge0}F_{2m+c}y^m\). Since \(F_{k+4}=3F_{k+2}-F_k\), one has \(H_2=1/L\), \(H_3=(2-y)/L\), and \(H_4=(3-y)/L\). For \(r=0,1,2\), put \(d=\lfloor2r/3\rfloor\). The formal derivative multiplies the coefficient of degree \(m\) by \(m\) after multiplication by \(y\). The residue-class generating function is
\[
G_r(y)=3yH'_{d+3}(y)+(r-1)H_{d+3}(y)-2H_{d+2}(y)
+\frac{4y}{(1-y)^2}+\frac{2d+6}{1-y}.
\]

With denominator \((1-y)^2L^2\), its numerators in ascending degree are

| \(r\) | Numerator coefficients |
| --- | --- |
| 0 | \(2,-2,-1,12,-9,2\) |
| 1 | \(4,-13,20,-6,-2,1\) |
| 2 | \(7,-22,33,-16,2\) |

The full series is \(G_0(x^3)+xG_1(x^3)+x^2G_2(x^3)\). Canceling the common factor \(1+x+x^2\) gives the ascending numerator coefficients
\[
2,2,3,-7,-9,-6,14,12,7,-7,-6,-3,0,1,1.
\]
The resulting denominator is \((1+x+x^2)(x-1)^2(x^6-3x^3+1)^2\), with constant coefficient 1. Coefficientwise multiplication by this denominator is therefore equivalent to Mathar’s proposed series quotient over the integers. The previously published word-length formula is the input to the generating-function question.

The neighboring entry A280429 concerns one initial string and credits Chai Wah Wu for its different generating function. The 2014 algorithmic paper cited in A280430 reconstructs a duplication history. A search by sequence number, conjecture author, proposed rational function, and preprint title located no earlier proof of Mathar’s A280430 conjecture. The 2017 preprint cited by OEIS was unavailable for direct inspection. [A280429](https://oeis.org/A280429) · [Brejová, Kravec, Landau, and Vinař](https://doi.org/10.1098/rsta.2013.0133)
