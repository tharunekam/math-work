# Four inputs must be both large and rough on (1,2,c)

If (1,2,c), c>2, has six positive integral inputs, then at least **four of the inputs x simultaneously satisfy x>300 and have a prime at least 53 dividing (1+x)(1+2x)**. This closes the possibility that several separate small or smooth inputs can coexist on a six-input curve.

Let U be the union of all heights 1 through 300 and all 47-smooth supported heights, the latter meaning every prime of (1+x)(1+2x) is at most 47. The 757 supported heights and the 300 small heights overlap in 102 places, so |U|=955. Across all integer c>2, exactly 23 coefficients give three distinct positive inputs from U. Each such curve has at most five inputs in total. The complete classification follows.

| c | All inputs from U | All positive inputs |
|---:|:---|:---|
| 23 | 1, 10, 840 | 1, 10, 840 |
| 53 | 1, 8, 12, 25, 840 | 1, 8, 12, 25, 840 |
| 145 | 24, 71, 840 | 24, 71, 840 |
| 149 | 1, 3, 73, 924 | 1, 3, 73, 924 |
| 187 | 2, 24, 92 | 2, 24, 92, 28560 |
| 211 | 4, 5, 104, 840 | 4, 5, 104, 840 |
| 287 | 24, 142, 840 | 24, 142, 840 |
| 359 | 8, 178, 337 | 8, 178, 337 |
| 367 | 2, 60, 182 | 2, 60, 182 |
| 551 | 4, 24, 274 | 4, 24, 274 |
| 597 | 3, 297, 357857 | 3, 297, 357857 |
| 1129 | 3, 31, 563 | 3, 31, 563 |
| 1887 | 22, 840, 942 | 22, 840, 942 |
| 3061 | 80, 84, 1529 | 80, 84, 1529 |
| 4187 | 13, 24, 2092 | 13, 24, 2092 |
| 7957 | 24, 220, 3977 | 24, 220, 3977 |
| 13301 | 19, 24, 6649 | 19, 24, 6649 |
| 19229 | 37, 840, 9613 | 37, 840, 9613 |
| 28901 | 9, 84, 14449 | 9, 84, 14449 |
| 73187 | 42, 127, 850, 36592 | 42, 127, 850, 36592 |
| 348727 | 24, 188, 174362 | 24, 188, 174362 |
| 542089 | 3, 80, 3363 | 3, 80, 3363, 271043 |
| 1217711 | 4, 220, 1104 | 4, 220, 1104, 608854 |

The separately classified smooth and small sectors account for 21 of these coefficients. Two further coefficients arise from genuinely mixed triples. On (1,2,359) the complete positive inputs are 8,178,337, with respective ordinates 663,63903,166140. On (1,2,597) they are 3,297,357857, with respective ordinates 224,177310,7397199810.

## Simultaneous coefficient search

The union is constructed directly from the integer interval and the earlier 757-row projection of Rafael von Känel and Benjamin Matschke's complete S-unit addition table. Each height h supplies the squarefree kernel d of (1+h)(1+2h), hence the raw coefficient equation 1+ch=d y². Each triple of distinct heights gives three simultaneous equations. The increasing-subset sieve visited 8,986,416 prefixes, discarded 8,853,241 prefixes by shared modular obstructions and retained 114,882 complete triples. On this frontier 27,610 additional local tests exclude a triple, 159 have a split equation, and 44,171 reuse the earlier completed norm systems. Counting the remaining triples up to identical normalized height and square-class data gives 42,942 additional systems. [Earlier smooth classification](../huff-progressions/smooth-unit-graphs/fifteen-prime-anchor/UnanchoredThree.md) [Earlier small classification](SmallInputCoefficients.md)

All 42,942 additional systems close by the original two-field exponent bound and explicit Pell representatives. There are 249,334 representatives and 119,306,691 modular exponent tests. Exactly 100 systems had no selected field with a principal period below the initial trial bound. Enlarging the trial produced a complete ordinary certificate in every case. No limit on the integer coefficient or input enters this deduction. After reversing the height gcd and testing the original equations, the projection gives the table above. The independent fixed-model solver determines all positive inputs on the 23 curves and records every ordinate in the manifest.

Run `node verify-mixed-three-inputs.mjs --all` for the complete certificate, including the inherited computations. Its `--projection` mode reconstructs U, all candidates and every fixed-fiber result using the stored 42,942 field vectors. [Exact projection and ordinates](mixed-three-inputs.json)

## An effective bound for every coefficient pair

Fix any positive integers \(a<b\), let \(c>b\), and order any six different positive inputs as \(x_1<\cdots<x_6\). Write \(L_1(t)=\log t\) and \(L_{i+1}(t)=\log L_i(t)\) whenever defined. For all sufficiently large \(c\), all four inputs \(x=x_3,x_4,x_5,x_6\) satisfy
\[
 x\ \gg_{a,b}\ \frac{(\log c)^{1/9}}{(\log\log c)^{4/9}}.
\]
For each \(\epsilon>0\), the same four inputs satisfy, for all sufficiently large \(c\) depending on \(a,b,\epsilon\),
\[
 P^+((1+ax)(1+bx))\ \ge\ (1-\epsilon)\,
 \frac{L_3(c)L_4(c)}{L_5(c)}.
\]
Here \(P^+\) denotes the greatest prime divisor. These estimates allow both the input threshold and its prime threshold to grow with the coefficient.

A pair of Pell equations gives the ninth-root estimate. Put \(h_i=x_i\) for \(i=1,2,3\), \(H=h_3\), and write \(1+h_i c=d_i y_i^2\), where \(d_i\) is the squarefree part of \((1+ah_i)(1+bh_i)\). Define \(k_{ij}=h_j-h_i\), \(U_{ij}=2h_ih_jc+h_i+h_j\), and \(D_{ij}=\operatorname{sf}(h_ih_jd_id_j)\). The identity \(U_{ij}^2-k_{ij}^2=4h_ih_j(1+h_ic)(1+h_jc)\) shows that \(\alpha_{ij}=U_{ij}+\sqrt{U_{ij}^2-k_{ij}^2}\) is an algebraic integer of norm \(k_{ij}^2\) when \(D_{ij}>1\). If any \(D_{ij}=1\), positive integer factorization of the difference of squares gives \(U_{ij}\le k_{ij}^2\), hence \(c\le H^2\).

Otherwise \(D_{12},D_{13},D_{23}\) are three different squarefree integers, since their product is a square. Each is \(O_{a,b}(H^6)\). For a positive nonsquare squarefree \(D\), there is a positive norm-one unit \(\epsilon>1\) in \(\mathbb Z[\sqrt D]\) with \(\log\epsilon\ll\sqrt D\log(2D)\). Indeed, for the maximal order the real quadratic class number formula gives \(2hR=\sqrt{\Delta}L(1,\chi_\Delta)\), where \(\Delta\le4D\). Summing the character through a full period and using partial summation on the tail bounds \(L(1,\chi_\Delta)\le\log\Delta+2\). A power of the fundamental unit of exponent at most three is one modulo \(2\mathcal O_K\), since the unit group of the two-dimensional quadratic ring modulo two has size at most three. Squaring that power ensures positive norm and gives a unit in \(\mathbb Z+2\mathcal O_K\subseteq\mathbb Z[\sqrt D]\).

For \(ij=12,13\), write \(\alpha_{ij}=A_{ij}\epsilon_{ij}^{n_{ij}}\) with \(k_{ij}\le A_{ij}<k_{ij}\epsilon_{ij}\). These \(A_{ij}\) are algebraic integers and their conjugates \(k_{ij}^2/A_{ij}\) are at most \(k_{ij}\). Thus each unit and each \(A_{ij}\) has logarithmic height \(O_{a,b}(H^3\log(2H))\). We may assume \(H<c\), since larger \(H\) already satisfies the claim. The two nonnegative exponents are \(O(\log(3c))\), since \(\alpha_{ij}\le 4H^2c+4H\) and positive norm-one integral units \(>1\) have a uniform lower bound above one.

Now \(h_3\alpha_{12}/(h_2\alpha_{13})\ne1\), since its equality to one would put the irrational \(\alpha_{12}\) in the intersection of two different quadratic fields. Moreover \(|\alpha_{ij}-4h_ih_jc|\le5H\), by subtracting \(k_{ij}^2/\alpha_{ij}\) from \(2U_{ij}\). Therefore the difference of this ratio from one is at most \(10H^2/c\). It is a product of powers of three positive numbers minus one: the two units and \(h_3A_{12}/(h_2A_{13})\), all in a real number field of degree four. Their logarithmic heights are each \(O_{a,b}(H^3\log(2H))\). Matveev's bound in degree four, with constant factors equal to one or exponent zero omitted, gives
\[
 \log c \ll_{a,b} H^9(\log(2H))^3\log\log(3c).
\]
The dependence on the two coefficients can also be kept explicit. Write \(W=(a+1)(b+1)\). The two unit heights are bounded respectively by absolute constants times \(W(h_1h_2)^{3/2}\log(2WH^3)\) and \(W(h_1h_3)^{3/2}\log(2WH^3)\), since \(h_id_i\le Wh_i^3\). A constant times the second bound also controls the coefficient \(h_3A_{12}/(h_2A_{13})\). Keeping these three factors separately yields the uniform estimate
\[
 \log c\ll W^3 h_1^{9/2}h_2^{3/2}h_3^3
 (\log(2WH^3))^3\log\log(3c)
\]
with an absolute implied constant. It holds directly in the split case, and also whenever \(H\ge c\). For fixed \(a,b,h_1,h_2\), the lower bound on the third input improves to \(h_3\gg_{a,b,h_1,h_2}(\log c)^{1/3}/(\log\log c)^{4/3}\).

For \(H\ge\log c\) the stated ninth-root result follows at once. Otherwise \(\log(2H)=O(\log\log(3c))\), giving the claimed lower bound for \(H\) and every larger input. [Matveev's bound in Bugeaud, Mignotte and Siksek, Theorem 9.4](https://oerior.uniud.it/wp-content/uploads/2018/12/BugeaudMignotteSiksek2006a.pdf#page=21)

An independent coarse bound has a short explicit constant. Put \(H=x_3\), let \(D\) be the squarefree part of \(\prod_{i=1}^3(1+ax_i)(1+bx_i)\), and set \(f(T)=\prod_{i=1}^3(1+x_iT)\). Multiplying the three square equations gives \(f(c)=Dy^2\) with \(y\) integral by prime valuations. The cubic has three simple roots. Its coefficients and \(D\) are bounded by \(M=[(1+aH)(1+bH)]^3\). The height bound of Bérczes, Evertse and Győry, Theorem 2.2, applied over the rational integers with \(n=3,s=d=1,Q_S=|D_K|=1\), gives the conservative numerical estimate \(\log c\le 12^{1000000}M^{4050}\). Keeping the actual product gives the stronger inequality \(\log c\le 12^{1000000}[(a+1)(b+1)]^{12150}(x_1x_2x_3)^{8100}\), since the coefficient bound and \(D\) are both at most \([(a+1)(b+1)]^3(x_1x_2x_3)^2\). In particular \(H\ge K_{a,b}(\log c)^{1/24300}\) with \(K_{a,b}=12^{-1000000/24300}[(a+1)(b+1)]^{-1/2}\). [Effective hyperelliptic bounds, pp. 730–731](https://doi.org/10.5486/PMD.2013.5748)

For any sufficiently large integer \(x\), put \(Y=\max(P^+(ab),P^+((1+ax)(1+bx)))\), and cancel the rational number \(b(1+ax)/(a(1+bx))\) into powers of \(t\) distinct primes at most \(Y\). Its difference from one equals \((b-a)/(a(1+bx))\). The absolute exponents are at most \(B=2+\log(b(1+bx))/\log 2\). Matveev's bound for a product of powers of positive rationals gives
\[
 \log\frac{a(1+bx)}{b-a}
 <1.4\,30^{t+3}t^{4.5}(1+\log B)\max(1,\log Y)^t.
\]
Bounded \(Y\) would give \(L_1(x)=O_{a,b,Y}(L_2(x))\), so \(Y\) tends to infinity with \(x\). Taking logarithms, the \(B\) factor contributes only \(O(L_3(x))\). Since \(t\le\pi(Y)=(1+o(1))Y/\log Y\), this yields \(L_2(x)\le(1+o(1))Y\log\log Y/\log Y\). Inverting the eventually increasing right side gives \(P^+((1+ax)(1+bx))\ge(1-o(1))L_2(x)L_3(x)/L_4(x)\). The previous height bound implies \(L_2(x)\ge L_3(c)+O_{a,b}(1)\) on each of the four inputs, proving the assertion. [Bugeaud, Mignotte and Siksek, Theorem 9.4](https://oerior.uniud.it/wp-content/uploads/2018/12/BugeaudMignotteSiksek2006a.pdf#page=21)

In particular, for any finite prime set and any fixed input cutoff, only finitely many \(c\) can admit three inputs which are below the cutoff or supported on that prime set. These exceptional coefficients are effectively computable. Enlarge the prime set to include the primes of \(ab(b-a)\). For any supported input the two rationals \(-a(1+bx)/(b-a)\) and \(b(1+ax)/(b-a)\) are units with sum one. Effective rational unit bounds give a finite height list. The same cubic bound then applies to each triple in its union with the small inputs. [von Känel, Corollary 7.2](https://doi.org/10.1112/tlms/tlu003)

The exact obstruction for two fixed inputs is simpler. Suppose an integer \(c_0>b\) realizes distinct \(h,k\), with positive roots \(u,v\) in \(d_hu^2=1+hc_0,\ d_kv^2=1+kc_0\). If \(D=hk d_hd_k\) is nonsquare, choose a positive solution \(P^2-DQ^2=1\) with \(P\equiv1,Q\equiv0\bmod hk\). Such a solution is obtained by powering any positive Pell unit in the finite norm-one residue group. The transformation
\[
 (u,v)\mapsto(Pu+h d_kQv,\ k d_hQu+Pv)
\]
preserves \(k d_hu^2-h d_kv^2=k-h\) and the integrality congruences. It produces infinitely many increasing coefficients \(c=(d_hu^2-1)/h\) with both marks. For square \(D\) the preceding difference-of-squares factorization gives only finitely many coefficients. Thus two fixed inputs can persist for infinitely many coefficients. On \((1,2,c)\) the pair \(1,3\) occurs for \(c=6u^2-1\) whenever \(18u^2-7v^2=2\). Starting from \((u,v)=(5,8)\), the positive transformation \((u,v)\mapsto(449u+280v,720u+449v)\) preserves this norm because \(449^2-126\cdot40^2=1\). It gives strictly increasing coefficients with those two inputs.
