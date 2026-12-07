# Mixed square covers on nine equal light-side vertices

Let a finite weighted bipartite tournament have exactly nine vertices in \(B\), all of weight \(w>0\). Allow any number of vertices in \(A\) of arbitrary real weights \(p_a\ge w\). With \(M\) the weight of any family of path triples meeting every alternating directed square,
\[
 t^3-(t-L)_+^3\le3\sum_v p_v(t-U_v)_+^2+8M .
\]
This includes all globally uniform nine-by-\(n\) supports. No integrality is assumed on the opposite part.

Normalize \(t=1\). For \(w\ge23/100\), the unconditional lattice-prefix estimate applies, since \(100/23\le87/20\). For \(w\le23/100\), the elementary Jensen estimate takes care of \(A,B\le1\) and \(L\le1\). In the outstanding range \(\mu=3(1-9w)_+^2\) satisfies \(\mu A\ge\mu\). If \(w\le9/50\), stage zero below already proves the result without a structural condition. Consider the middle interval \([9/50,23/100]\).

For an A vertex let \(E=\{i:b_i\to a\}\). A selected AAB path \(u\to b\to v\) with rows \(E,F\) has \(b\in F\setminus E\) and exactly \(h=|E\setminus F|\) possible completing B vertices. Write \(H\) for the maximum such \(h\), taking zero for an empty family of these paths. If \(H\le3\), replace each selected AAB path by an ABB face for each completion, at total cost at most three times the original. The sharp pure coefficient \(k=9-3\sqrt5\) has \(3k<8\). The remaining possibilities are exhaustive:

| Stage | Admissible selected paths | Required witness |
|---|---|---|
| 1 | \(h\le4\) | \(h=4\) |
| 2 | \(h\le5\) | \(h=5\), with \((|E|,|F|)\ne(5,1)\) |
| 3 | \(h\le4\), or \(h=5\) with \((|E|,|F|)=(5,1)\) | The latter case |
| 4 | Any | \(h\ge6\) |

**Priced conversion.** A chart supplies integers \(d_k\ge1\) for \(0\le k\le9\). Give an ABB face with A row \(E\) relative price \(c_E=8/d_{|E|}\). The verifier checks \(h\le\max(d_{|E|},d_{|F|})\) for every admissible completed AAB path with these masks. For each completion add the less expensive of the two ABB faces: the combined priced cost of the replacements divided by the original path weight is at most
\[
 h w\min(c_E/p_v,c_F/p_u)\le h\min(c_E,c_F)\le8 .
\]
Original ABB faces have price at most eight. Sort the nine B vertices by nondecreasing priced outgoing A mass, using row weights \(p_a c_{E_a}\). The minimum pure ABB cost is \(\sum_a p_a c_{E_a} w^2 J(E_a)\), with \(J(E)=\#\{i<j:i\in E,j\notin E\}\); each B pair pays the smaller full middle class. Hence the expression is at most \(8M\). Cardinalities and difference sizes are invariant under the sorting.

**Two witness rows.** A chart supplies nonnegative \(q_i,G\). Its row surplus is
\[
 s_E=3(1-(9-|E|)w)_+^2+c_E w^2 J(E)-\mu-w\sum_{i\in E}q_i .
\]
The checker establishes \(s_E\ge0\) for every mask \(E\), and \(s_E+s_F\ge G\) for every required witness pair of the selected stage. Stages 1–4 have two distinct actual A rows \(u,v\) with these masks. Since each has weight at least \(w\), the total surplus is at least \(wG\). Stage zero uses \(G=0\).

The identity \(\sum_{a:i\in E_a}p_a=U_{b_i}\) and the scalar inequality \(3(1-V)_+^2+q_i V\ge q_i-q_i^2/12\) now give
\[
3D_1+8M\ \ge\ \mu+wG+w\sum_i(q_i-q_i^2/12)\ \ge\ 1.
\]
The last inequality is part of the same chart. The signed-BigInt checker minimizes each quadratic exactly on its rational chart, including its interior vertex when applicable. It checks all 512 masks independently, every permitted source/sink pair for every used price profile, and the witness surplus bound using individual exact row minima. The five stage files are stored together in `nine-real-charts.json`. Run `node verify_nine_real.mjs` in its directory. The 66 charts require 33,792 row checks and 302,778 witness-surplus checks. The source and receipts are native exact finite arithmetic; the formal registered target still requires a separate full proof.
