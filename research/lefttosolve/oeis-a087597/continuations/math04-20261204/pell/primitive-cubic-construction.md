# Finite construction of every cubic at a fixed terminal output index

Consider the genuine plateau identities from the [inverse construction](inverse-output-construction.md) whose centered input root is \(R=r_0+r_1X+r_3X^3\), normalized by \(r_0>0\). Write the triangular output index as \(S=s_0+s_1X+s_2X^2\), with \(s_0\ge0\) and \(s_1,s_2>0\). The nonconstant \(r_i\) are even integers and \(r_0\) is odd. The result below is an effective finite search for every such identity with **fixed \(s_0\)**, up to the substitution \(X\mapsto10^mX\). There is no a priori coefficient or leading-shift bound in this construction.

Let \(B_i=[X^i]5(S^2+S)\). Inverting a group of unsigned difference digits gives its signed integer \(E_i\), with the running input digit always between 0 and 9. Conversely, a specified signed integer and starting digit determine the unsigned word and the ending digit uniquely. Put \(y_0=2s_0+1\). The coefficient equalities needed below are
\[
 B_1=5y_0s_1,\quad B_3=10s_1s_2,\quad B_4=5s_2^2,
 \qquad E_1=-r_0r_1/4,\quad E_3=-r_0r_3/4,\quad E_4=-r_1r_3/4.
\]
Inverting the finite terminal group \(B_0\) determines all choices of \(r_0\) and the initial digit before group 1. The [sharp signed-word estimate](../independent/digit-ratio-review.md) gives \(|E_i|\le B_i\le19|E_i|\). Also \(\nu_{10}(B_i)=\nu_{10}(E_i)\) for nonzero groups, where \(\nu_{10}=\min(v_2,v_5)\), by the lowest nonzero digit.

The top digit \(h\) is one of \(2,5,8\). Its matching absolute leading coefficient is \(4,2,8\), respectively, times \(10^j\), \(j\ge0\). We may replace \(X\) by \(10X\) to assume \(j\ge2\); a solution with smaller \(j\) would give a solution with \(j+3\). Set \(A=\pm100\cdot(4,2,8)_h\) and \(r_3=A10^n\), \(n=j-2\ge0\). Choose the digit entering group 3. Decoding \(-r_0 A/4\) at that digit gives the base unsigned word \(10M\) and the ending digit. The signed value is a nonzero multiple of ten, making \(M\) a positive integer. Multiplying the signed value by \(10^n\) inserts \(n\) initial zero jumps. Hence these choices determine
\[
 s_1s_2=M10^n.
\]
Since \(|E_4/E_1|=|A|10^n/r_0\), the sharp estimate above also gives, with \(\lambda=r_0 M^2/(|A|y_0)\),
\[
 \lambda/19\ \le\ s_1^3/10^n\ \le\ 19\lambda.
\]

Write \(M=2^a5^bUV\), with \(U,V\) positive and prime to 10. There are finitely many factor choices for \(U\). Put
\[
 s_1=U2^p5^q,\qquad
 s_2=V2^{n+a-p}5^{n+b-q}.
\]
Write \(p=m+p_0,q=m+q_0\) with \(m=\min(p,q)\) and \(\min(p_0,q_0)=0\). Let \(w=1+v_5(y_0)\), and let integers \(\ell,H\) be the minimum and maximum of \(v_2(A/r_0),v_5(A/r_0)\). Because \(E_4/E_1=A10^n/r_0\), the difference \(\nu_{10}(B_4)-\nu_{10}(B_1)-n\) belongs to \([\ell,H]\). Substituting the two representations for \(s_i\) gives \(n=3m+n_0\), where
\[
 n_0=\delta-\min(2a-2p_0,1+2b-2q_0)+\min(p_0,q_0+w),
 \qquad \ell\le\delta\le H.
\]
Consequently
\[
  \lambda/19\le U^3 2^{3p_0}5^{3q_0}/10^{n_0}\le19\lambda.
\]
This last double inequality is an effective finite cutoff without logarithms. For \(p_0=z,q_0=0\), once \(2a-2z\le1+2b\) and \(z\ge w\), each \(n_0=2z+C_\delta\) and the middle expression decreases geometrically by \(8/100\) per step. Stop when even its largest value over \(\delta\) lies below the lower bound. For \(p_0=0,q_0=z\), once \(1+2b-2z\le2a\), each \(n_0=2z+C_\delta\) and the middle expression increases geometrically by \(125/100\). Stop when its smallest value exceeds the upper bound. Every test uses rational arithmetic.

For a surviving profile choose the least \(m_{\min}\ge0\) making \(n=n_0+3m\), \(n_0+2m+a-p_0\), and \(n_0+2m+b-q_0\) nonnegative. Test the single representative \(m_*=m_{\min}+v_5(r_0)+2\). To see why it suffices, increasing \(m\) by one scales \(s_1,s_2,r_3\) by \(10,100,1000\). Consequently each \(B_i\) scales by \(10^i\) and just inserts zero jumps. At \(m_{\min}\), there are finitely many pairs \((E_1,\text{end digit})\); at every larger \(m\) exactly the same choices occur with \(E_1\) multiplied by \(10^{m-m_{\min}}\). The required \(r_1=-4E_1/r_0\) then scales by ten per step. Since \(r_0\) is odd, its only denominator factor removable by this scaling is 5; by \(m_*\) all such factors are cleared, leaving the required factor of four. Any other denominator prime persists forever. The remaining signed groups \(E_2=-r_1^2/8\), \(E_3=-r_0r_3/4\), and \(E_4=-r_1r_3/4\) scale by \(10^2,10^3,10^4\) per step, exactly as their corresponding \(B_i\) do. The starting and ending digits stay fixed. Thus a solution anywhere among the integral representatives gives one at \(m_*\). Checking all digit identities there completes the finite construction.

The computation for \(0\le s_0\le2000\) found 23 admissible terminal indices and 26 initial digit/root states. It tested 287,464 profiles after the archimedean and valuation bounds. Of these, 441 passed the unsigned whole-word digit test, and none satisfied all signed square equations. A second run took the output indices of the 124 historical source seeds: those seeds gave 112 distinct output indices, six of which admitted a terminal state in this construction, and none led to a cubic identity. An actual finite decimal output drops the edge from the top input digit to a padded zero, so a source seed need not itself produce an admissible terminal state. Neither terminal set exhausts all \(s_0\). [Exact solver](primitive_cubic.py) · [Terminal interval receipt](primitive-cubic-terminals.json) · [Source-seed receipt](primitive-cubic-seeds.json)
