# Independent review of the finite cubic reduction at fixed terminal output index

For a fixed nonnegative integer $s_0$, the construction gives a finite search for the previously identified separated-plateau identities with centered input root $R=r_0+r_1X+r_3X^3$ and output triangular index $S=s_0+s_1X+s_2X^2$. Here $r_0>0$ is odd, $r_1r_3\ne0$, and $s_1,s_2>0$. Completeness is up to substituting $10^m X$ for $X$. Neither the nonconstant coefficients nor the leading decimal shift receive an arbitrary search cutoff. The proof gives no global bound on $s_0$ and makes no assertion about input shapes outside this cubic plateau.

| Reviewed source | SHA-256 |
|---|---|
| [Construction](../pell/primitive-cubic-construction.md) | d29ba526bfc7da1d09b2d38ce486280d35acd95a60cc865416bfba51feea6a10 |
| [Solver](../pell/primitive_cubic.py) | 2d586173e8c409fe22f596220067f0ca362721950c4f513d68648d6a16e97590 |
| [Terminal interval receipt](../pell/primitive-cubic-terminals.json) | a4b47daadbe9409bed53b8f7b599348881cb2a5760bad90dcebc6716366f941b |
| [Historical-seed receipt](../pell/primitive-cubic-seeds.json) | 129f6047a890d8e1e3a7e62b1a176a7da9501424f0dc580c8198091ad3cd942c |
| [Terminal and signed-group routines](../pell/inverse_cubic.py) | a919930e679fafe4ac7080a92043946160f2839c74d72e268c5dc65acbd5a8e8 |
| [Valuation and digit-path routines](../pell/inverse_cubic_shifts.py) | f5fbc7888acd283919c585f4bc7e3a9ae449a1776cdb81f843818c179fc9df11 |
| [Sharp signed difference bound](digit-ratio-review.md) | 884caec8ca7ffc5039f19d00419e900d6f8cef3b2545aa03d3eb0f306443dc8d |

## Why there are finitely many normalized profiles

The finite bottom word gives all admissible $r_0$ and starting digits. The leading digit and sign give a fixed signed $A$ with $r_3=A10^n$ after shifting the argument, and $n\ge0$. A starting digit for the third difference group fixes its unsigned base value $10M$ from its signed value $-r_0A/4$. This signed value is a nonzero multiple of ten for all three top digits. The digit decoder therefore gives $M>0$. Increasing $n$ just inserts zero jumps at the low end of this group, so $s_1s_2=M10^n$.

Let $y_0=2s_0+1$. The ratios of the corresponding fourth and first unsigned and signed groups are $s_2^2/(y_0s_1)$ and $|A|10^n/r_0$, respectively. The sharp signed-word bound puts their quotient in $[1/19,19]$. Hence
$$
\lambda/19\le s_1^3/10^n\le 19\lambda,\qquad
\lambda=\frac{r_0M^2}{|A|y_0}.
$$
The 2- and 5-adic valuations of the signed and unsigned groups need not individually agree. Their common number of trailing decimal zeros, $\nu_{10}=\min(v_2,v_5)$, does agree. This is precisely the invariant used in the program.

Write $M=2^a5^b UV$, with $U,V$ positive and prime to ten, and let $s_1=U2^p5^q$. The $s_2$ valuations are forced to be $n+a-p$ and $n+b-q$. Put $m=\min(p,q)$, $p=p_0+m$, $q=q_0+m$, and $n=n_0+3m$. At least one of $p_0,q_0$ is zero. If $\ell,H$ are the minimum and maximum of $v_2(A/r_0),v_5(A/r_0)$, the elementary inequality for the difference of two minima gives
$$
\ell\le \nu_{10}(B_4)-\nu_{10}(B_1)-n\le H .
$$
Indeed the signed group ratio is $A10^n/r_0$. On the unsigned side the two minima are $\min(2(n+a-p),1+2(n+b-q))$ and $\min(p,q+1+v_5(y_0))$. Substitution gives exactly the program’s interval for $n_0$, of fixed width $H-\ell$. It permits negative $n_0$.

For $p_0=z,q_0=0$ and sufficiently large $z$, both interval endpoints increase by 2 per unit increase in $z$. The upper and lower values of $U^3 2^{3z}10^{-n_0}$ then decrease by a factor $8/100$. In the other branch $p_0=0,q_0=z$, the corresponding values increase by a factor $125/100$. The code checks the inequalities selecting the respective eventual minima *before* using either monotone stopping condition. Since $\lambda$ is strictly positive, each branch terminates. The open inequalities used to stop allow exact equality with an endpoint to pass to the full test.

## Why a single integral representative suffices

The ceiling operations in the code choose the least nonnegative $m_{\min}$ for which $n=n_0+3m$ and both valuations of $s_2$ are nonnegative. Moving from $m$ to $m+1$ multiplies $s_1,s_2,r_3$ by $10,100,1000$. Each unsigned coefficient word $B_i$ then simply gains $i$ initial zero jumps in the least-significant-first order. Hence each path, its boundary digits and its signed value correspond bijectively after the prescribed decimal shifts.

In group 1 the required $r_1=-4E_1/r_0$ consequently scales by ten per step. Since $r_0$ is odd, the only denominator prime that a decimal shift can clear here is 5. A denominator prime other than 5 persists for every representative. At $m_*=m_{\min}+v_5(r_0)+2$, every removable denominator has been cleared, and integral $r_1$ has the required factor of four. Groups 2, 3 and 4 depend on $r_1^2/8$, $r_0r_3/4$ and $r_1r_3/4$, respectively. Their signed and unsigned words both scale by powers $10^2$, $10^3$ and $10^4$. In particular, when an original working representative is *larger* than $m_*$, the corresponding integral words at $m_*$ can be scaled back up and compared; equality and boundary digits at the larger scale imply equality at the smaller one. This justifies testing a single $m_*$ on either side of an original solution. The final exact tests enforce the group 2 and 4 signs and all digit boundaries, and the group 3 word already came from exact decoding.

## Independent checks and limits

As a comparison independent of the program’s valuation normalization, I directly paired divisors of $M10^n$ for $s_0=0,1,2,3$ and $0\le n\le4$, enumerating all base terminal and top digit choices. Of the raw cases, 5,584 passed the ordinary size and trailing-zero tests, representing 4,292 distinct normalized profiles. Every such profile appeared among the primitive representatives produced for the same four terminals. This comparison tests the passage from actual coefficient pairs to the normalized search.

I re-executed both frozen searches. Their complete parsed JSON results matched the saved receipts, with exit code zero and empty standard error. The first covered all 2,001 integer terminals from 0 through 2,000. Of these, 23 admitted a low-word state, giving 26 such states; 287,464 profiles reached the exact size-filtered stage, 441 passed the unsigned digit-path test, and none satisfied all signed equations. In the second run the three source seed files matched their historical W07 manifest hashes and contained 124 distinct input values in total. Their output indices gave 112 distinct terminals, six with a low-word state. Again no cubic identity survived. These counts describe fixed finite terminal sets and do not bound all possible $s_0$. The review and programs supply no Lean receipt or resolution of A087597.
