# A branching decimal construction with common centered-square factor

Let \(D(m)\) be the integer formed by absolute differences of consecutive decimal digits of \(m\). There is an explicit family of decimal words, formed by freely inserting four fixed blocks, for which the two integers whose squareness would give triangularity have the exact form
\[
               8m+1=121K,\qquad 8D(m)+1=9K.
\]
For every prescribed integer modulus \(M\ge1\), infinitely many words in this same family have \(K\) a square modulo \(M\). A single **integer** square \(K\) would make both \(m\) and \(D(m)\) triangular. The construction below gives a recurrence for the possible \(K\)'s. Its orbit has not been shown to contain any integer square, let alone infinitely many.

## Reading the decimal relation exactly

The desired proportionality of the centered roots \(11:3\) leads to \(9m-121 D(m)=14\). Read digits from units to most significant. At the current digit \(a\), with integer carry \(c\), the next digit \(b\) is allowed if
\[
            c'=(c+121|a-b|-9a)/10
\]
is an integer. The next state is \((b,c')\). Initialize \(c=14\); stop at a *nonzero* top digit \(a\) exactly when \(c=9a\). Indeed after reading the edges up to digit \(a_j\), multiplying the current carry by \(10^j\) gives
\[
   10^jc_j=14+121\sum_{i<j}|a_i-a_{i+1}|10^i-9\sum_{i<j}a_i10^i.
\]
The terminal equation accounts for the top digit and its absence from the difference word. This proves both directions. All reachable carries are bounded, for instance by the invariant interval \([-9,121]\). From the relation, \(9(8m+1)=121(8D(m)+1)\); coprimality of 9 and 121 gives the common positive integer \(K\). If either discriminant is a square, so is \(K\). Conversely if \(K=z^2\), \(z\) is odd and the triangular indices are \((11z-1)/2,(3z-1)/2\).

The following words are written **units first**. Read the entire initial string, then any finite sequence of the four return strings, then the entire terminal string. Each digit after the initial units digit requests one transition.

| Purpose | Digit string, units first | Length |
|---|---|---:|
| Initial | `169540410522890836235784013` | 27 |
| Return 0 | `16451523054649784013` | 20 |
| Return 1 | `562694405528034649784013` | 24 |
| Return 2 | `1645152169540410522890836235784013` | 34 |
| Return 3 | `16451521633989410522890836235784013` | 35 |
| Terminal | `56263274` | 8 |

The initial string starts at \((1,14)\) and reaches \((3,25)\). Each return string takes \((3,25)\) to itself; the terminal string takes it to \((4,36)\). These finitely many integer transitions are checked in the accompanying program. None of the return strings is a prefix of another, so each of the \(4^j\) choices of \(j\) strings gives a distinct integer. In particular the exact relations hold for an unbounded, freely branching family. [Direct certificate](certificate.py)

## An integer recurrence and its modular orbit

Reverse the terminal string to obtain \(H=47{,}236{,}265\). Reverse the initial string to obtain \(L=310487532638098225014045961\) and set \(T=10^{27}\). Start the high decimal prefix at \(v=H\). For a return string \(u_i\) of length \(w_i\), put \(B_i=10^{w_i}\) and let \(A_i\) be the integer represented by its reversal, with its prescribed length retained. Appending the block in ordinary digit order replaces \(v\) by \(B_iv+A_i\). After any sequence, take \(m=Tv+L\). This generates exactly the preceding family, with the order of the freely chosen return strings reversed.

The initial value is \(m_0=47236265310487532638098225014045961\) and \(K_0=(8m_0+1)/121=3123058863503307943014758678614609\), with \(K_0\equiv1\pmod{36}\). Put \(z=(v-H)/121\). It starts at zero and evolves by the following integer maps:
\[
 f_i(z)=B_i z+b_i,\qquad b_i=\frac{H(B_i-1)+A_i}{121},\qquad K=K_0+8Tz.
\]
The constants \(b_i\) for \(i=0,1,2,3\) respectively are
\[
\begin{split}
&39038235793791691280870076,\\
&390382357937916912651450060000,\\
&3903823579379134928768448348268260870076,\\
&39038235793791349287684483483462260870076.
\end{split}
\]
Their integrality can also be read from the two accepted words with and without the relevant insertion, since \(T\) is coprime to 121.

For a modulus \(N\) coprime to ten, each \(f_i\) is a permutation. Positive compositions of these maps generate a group on the finite residue classes, since an inverse permutation is a nonnegative power of the same permutation. The maps \(f_i f_0\) and \(f_0 f_i\) have the same slope. Composing the former with the inverse of the latter gives translation by
\[
                     \Delta_i=(B_i-1)b_0-(B_0-1)b_i.
\]
For \(i=1,2,3\) the three integers are
\[
\begin{split}
 &16115413319702123120960169189924,\\
 &3419935759748752553008882932654556576980000000,\\
 &34199357597487447565223241848689691770980000000 .
\end{split}
\]
The first two have greatest common divisor 396 and all three have greatest common divisor 36. Bézout's identity therefore supplies translation by 36 modulo every such \(N\), including when \(N\) shares a factor with 36. The orbit of zero contains every multiple of \(\gcd(36,N)\). Since \(8T\) is invertible modulo \(N\) and \(K_0\equiv1\bmod36\), this yields some reachable \(z\) with \(K_0+8Tz\equiv1\bmod N\). In fact there are arbitrarily long words with this property: insert a full permutation order of any one return map as often as desired. Their integer lengths grow while their residues stay fixed.

Every word ends in decimal digit one. The equation \(121K=8m+1\) therefore gives \(K\equiv1\bmod8\) and \(K\equiv4\bmod5\). The former condition makes \(K\) a square modulo every power of two; an odd square root modulo \(2^a\), \(a\ge3\), lifts to one modulo \(2^{a+1}\) by choosing between that root and its translate by \(2^{a-1}\). The latter condition makes \(K\) a square modulo every power of five by the simple-root lifting rule. For an arbitrary \(M\), apply the word construction to its part \(N\) coprime to ten and combine these roots using the Chinese remainder theorem. This proves the local assertion with unbounded word lengths, using a common modular square factor for both discriminants.

## The remaining global equation

A solution in this explicit construction amounts exactly to finding a finite composition of the four maps with
\[
                K_0+8\cdot 10^{27}\, f_{i_j}\cdots f_{i_1}(0)=t^2
                \qquad (t\in\mathbb Z).
\]
The modular construction supplies words depending on the modulus. It does not prove that any individual word satisfies this integer equation. Infinitely many distinct solutions of this equation would resolve the original A087597 question.

As a direct calculation, the productive graph of the full relation has 209 states and 228 edges. The program enumerated every accepted integer of up to 110 decimal digits, before restricting to the four return strings. It found 13,554 words, with no square \(K\). Separately it evaluated the original decimal differences for all 341 words with up to four return blocks and produced explicit modular examples up to modulus 171,171. The finite counts are checks on the implementation, not a bound for the integer equation. [Carry enumerator](word_candidates.py) · [Exact checks and recorded outcomes](results.json)
