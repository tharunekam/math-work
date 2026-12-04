# Degree-six extension with a linear lower part

Let \(R,S,Y=2S+1\) be an old quartic upper profile from the [fixed-linear reconstruction](quartic-linear-construction.md), with matched groups 3–6. The old centered input uses coefficients \((r_0,r_1,r_2,0,r_4)\), and the old output index uses \((s_0,s_1,s_2,s_3)\); all three nonconstant output coefficients are positive. Let \(d_3\) be the output digit after reading the old signed group 3, hence the digit entering the old group 4.

Consider
\[
  R'=A_0+A_1X+KX^2R,\qquad Y'=V_0+V_1X+KX^2Y,\qquad K=10^b.
\]
The new input has degree six and second-highest exponent four, and the new output index \((Y'-1)/2\) has degree five. We preserve the prescribed path of the original groups 4–6. In new groups 8–10, signed and unsigned words are exactly the corresponding original words multiplied by \(K^2\), since the new low-linear cross terms have lower degrees. They insert only zero jumps and keep the boundary digits and top digit. Group 7 must therefore exit at the old \(d_3\).

We use the positive odd centered terminal \(V_0\), the two signs of its compatible odd input centered root \(A_0\), and the incoming digit \(d_0\) after the terminal group. The coefficient \(Kr_0\) of \(X^2\) in \(R'\) must be divisible by four. Since the old \(r_0\) is odd, \(b\ge2\). The new linear input coefficient \(A_1\) must be divisible by twenty. If \(A_1=0\), the first signed group vanishes and hence \(V_1=0\); this is precisely the [constant extension](quartic-to-sextic.md). In the rest assume \(A_1\ne0\). Positivity of the first unsigned group then forces \(V_1>0\).

Let \(E_i,B_i\) denote the prior signed and unsigned groups, and start with
\[
  E'_7=K^2E_3-KA_1r_4/4,\qquad B'_7=K^2B_3.
\]
Invert \(B_3\) over every incoming digit ending at \(d_3\). Each possible signed word \(e\) forces
\[
    U=A_1/K=4(E_3-e)/r_4.
\]
Its denominator contains only twos and fives. Let \(K_0=10^{b_0}\), where \(b_0\ge2\) is least with \(U_0=K_0U\in20\mathbb Z\). Every permitted scale is then \(K=tK_0\) for a nonnegative integral decimal power \(t=10^z\).

Read the signed word \(-A_0U_0/4\) from the known terminal digit \(d_0\), obtaining unsigned value \(F_1\). The new signed first group is \(t\) times that word, with the same entering digit. Thus
\[
       V_1=2tF_1/(5V_0).
\]
In particular \(F_1\) is divisible by the part of \(V_0\) prime to ten. The new signed word in group 5 is \(t^2 K_0 e_5^*\), with
\[
  e_5^*=K_0E_1-U_0r_2/4\in\mathbb Z.
\]
For each possible digit entering group 5, read \(e_5^*\) to obtain unsigned value \(F^*\). The new unsigned group is \(t^2 K_0F^*\). On the other hand,
\[
   B'_5=K^2 B_1+5K(V_0s_3+V_1s_2).
\]
Writing \(L=F^*-K_0B_1\), these two groups imply
\[
   tL=5(V_0s_3+V_1s_2),\qquad
   t(V_0L-2s_2F_1)=5V_0^2s_3.
\]
Hence \(L>0\). For each terminal and choice of high and middle signed words, the latter equation gives exactly one rational candidate \(t\), and its denominator must be positive. Retain it only if it is a positive integral power of ten, including one, and \(V_1=2tF_1/(5V_0)\) is even integral.

Multiple choices of the incoming digit of group 7 can yield the same \(U\), and different trial digits entering group 5 can yield the same \(L\). Deduplicating either value cannot lose a successful polynomial. An exact final pass starts at the given units digit, checks the terminal group and all ten positive groups of the two candidate polynomials in order, and checks their top digit and \(3\mid R'(1)\). Thus every seam is checked on the actual digit sequence, independently of the auxiliary digit choices. For \(i>0\) the comparison is between the unsigned reading of \(-[X^i](R')^2/8\) and the integer \(5[X^i](Y')^2/4\). A successful row gives an ordinary polynomial certificate, subject to direct decimal rechecking before any claim. [Implementation](quartic_to_linear_sextic.py)

## Finiteness with unrestricted new terminal

For each fixed old upper path, all linear extensions above can also be enumerated without an imposed terminal bound. In the scale equation \(t(V_0L-2s_2F_1)=5V_0^2s_3\), the terminal \(V_0\) is odd, so
\[
       0\le z=v_2(t)\le v_2(s_3).
\]
At each of these finitely many \(z\), the other equation gives \(s_3V_0+s_2V_1=10^zL/5\) with both variables positive and \(V_1\) divisible by \(2^{z+1}\). For an efficient upper bound put \(W=10^z L/5\), discarding a noninteger. Write \(V_1=2^{z+1}w\). The least positive solution \(w\) of
\[
    2^{z+1}s_2w\equiv W-s_3\pmod{2s_3}
\]
gives the largest possible odd \(V_0=(W-2^{z+1}s_2w)/s_3\); a nonsolvable congruence or nonpositive value leaves no pair. Taking the largest bound over the finitely many upper paths, \(U,L,z\) gives a uniform terminal cap \(V_{\max}\). Every possible \(A_0\) then satisfies \(A_0^2\le10V_{\max}^2-1\) by the terminal signed/unsigned inequality. Thus the terminal enumeration and the preceding exact algorithm are finite. This proof does not impose an arbitrary bound on \(b,A_0,V_0,A_1,V_1\). [Cap and exhaustive-terminal program](linear_sextic_terminal_bound.py)

## Scopes of the numerical runs

For the prior range \(1\le |r_1|\le6000\) there were 24,537 old upper occurrences. In a separate enumeration the underlying \((R,S)\) coefficient pairs, the tuples with old group-3 incoming digit and top digit, and the tuples with old group-4 incoming digit and top digit each had 24,537 distinct values. The four fixed-terminal batches used all 60 original verified terminal rows with both signs of \(A_0\), hence 120 oriented choices. They gave 47,305 nonzero upper ratios counted across profiles, 360,481 profile and terminal choices passing the coprime-part filter with at least one positive difference, and two exact decimal-scale occurrences. Both failed group 2. One gave 50,012,350 instead of 27,087,500 and the other 12,041,985 instead of 1,183,250. [Two exact scales and their first failing groups](quartic-to-linear-sextic-exact-scales.json)

The separate smaller computation restricts the original profiles to \(1\le|r_1|\le200\). Their 135 upper paths produced 430 positive congruence bounds across 28 paths, with \(V_{\max}=242{,}922{,}499\), hence \(|A_0|\le768{,}188{,}391\). Its separate terminal receipt specifies the actual all-terminal run. The source profile restriction still includes the earlier quartic construction's old coefficient and end filters. These results decide neither the generic degree-six polynomial problem nor the sequence's infinitude. [All-terminal receipt for the 135 profiles](linear-sextic-all-terminal-001-200.json)
