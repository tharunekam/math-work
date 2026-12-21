# Square divisors at a prescribed first denominator

Let $x>0$ be a candidate first denominator, $f$ its offset, and $L$ a nonnegative weight. The question is whether two divisors $a,b$ of $x$ satisfy $f\mid a+Lb$.

For each $D\mid x^2$, set $G=\gcd(D,x)$, $C=D/G$, and $A=x/C$. The integer $C$ divides $x$. The original condition is equivalent to the existence of a square divisor satisfying $fC\mid x+LD$. Its canonical pair is $(A,G)$. All ordered divisor pairs with $D a=xb$ are exactly $(A/t,G/t)$ for positive $t\mid\gcd(A,G)$. Such a contraction works exactly when $ft\mid A+LG$. This gives the actual number of ordered pairs, including all possible common scales.

When $f=5x-n>0$, the second branch has an additional simplification valid without any coprimality assumption. Its condition is $f\mid A(1+5D)$ for some $D\mid x^2$. Thus $f\mid1+5D$ is sufficient at every input. At a primitive first denominator, equivalently when $\gcd(x,n)=1$, the first target is $f\mid x+D$ and the second is $f\mid1+5D$. Every admissible $x$ at a prime $n$ is primitive because $0<x<n$.

Dropping the factor prematurely can change the answer in opposite directions. At $n=4,x=2,f=6,D=4$, the unscaled test $6\mid2+4$ passes although no first-branch divisor pair exists. At $n=6,x=2,f=4$, the pair $(2,1)$ satisfies the second branch although $4\nmid1+5D$ for every $D\mid4$.

An independent replay exhausts 450,300 eligible choices of $(n,x)$ through $n=1500$, comprising 32,418,385 ordered divisor pairs and 9,904,658 square divisors. The contraction enumeration recovers all 32,418,385 ordered pairs and matches both weighted counts exactly: 93,146 first-branch and 214,048 second-branch pairs. The primitive simplification agrees at every one of the 273,675 primitive choices. Across all choices the unscaled first test adds 12,641 false positives, and its second counterpart misses 25,594 genuine hits.
