# Sharp clipped prices for all mixed square covers

Let \(A,B\) be the parts of a finite weighted bipartite tournament, \(p_v\) its weights, \(U_v\) outgoing masses, \(L\) total mass, and \(D_t=\sum p_v(t-U_v)_+^2\). Write \(k=9-3\sqrt5\), and \(r_t(x)=1\) if \(0\le x\le t\), \(r_t(x)=t/x\) if \(x>t\). For an AAB path \(u\to b\to v\) define its completing mass
\[
 h_{uv}=\sum_{\{d\in B:\ v\to d\to u\}}p_d .
\]
Let \(\mathcal F\) be any selected square cover. Define the following explicit sum:
\[
 W_B=\sum_{\substack{F=\{b,a,d\}\in\mathcal F\\F\ {\rm ABB}}}
        p_b p_a p_d\, r_t(U_a)
 + \sum_{\substack{u\to b\to v\in\mathcal F\\{\rm AAB}}}
        p_b h_{uv}\,\min\{p_u r_t(U_u),p_v r_t(U_v)\}.
\]
Define \(W_A\) by interchanging parts. With no atom-size or cardinality restrictions and allowing both missing types,
\[
 t^3-(t-L)_+^3\le3D_t+k\min(W_A,W_B).
\]
More precisely the weighted minimum pure covers in the clipped prices below give an upper bound on the required charge even smaller than \(W_A,W_B\).

**Clipped prefix inequality.** At \(t=1\) take any \(0\le K\le6\); price every ABB face through \(a\) by \(c_a=K r_1(U_a)\) times its mass. Sort \(B\) in nondecreasing order of \(\sum_{b\to a}p_ac_a\), and let \(J_a\) be the flagged row inversion area. Then for \(S=\min(B,1)\),
\[
3(1-U_a)_+^2+c_aJ_a\ \ge\
3(1-S)^2+K\int_{[0,S]\ {\rm flagged}}(1-u)\,du .
\]
For \(U_a\le1\) this is the unit-price prefix bound in SHARP_ONE_TYPE_BLOCK.md. For \(U_a>1\) take \(s\) to be the unit-prefix flagged mass and \(j\) the prefix inversion area. Then \(j\le s(1-s)\), \(J_a\ge j+s(U_a-1+s)\), and the prefix integral is \(j+s^2/2\). The difference has coefficient \(c_a-K\le0\) on \(j\). At \(j=s(1-s)\) it is \(s(c_aU_a-K)+Ks^2/2=Ks^2/2\ge0\). The original prefix dual argument therefore applies unchanged, using the original B-outgoing masses in the deficit term. In particular, for \(B\ge t>0\) the lower bound for the pure clipped cost with general \(K\) is \(t^3(K/2-K^2/36)\). On the former sharp all-ABB examples \(U_a<t\), so the infimum is again attained in the limit. At \(K=k\), the lower bound is \(t^3\), and the small-part cases follow by the same prefix-tail and Jensen estimates as for the pure theorem.

**Conversion.** Keep each selected ABB face at its clipped price. For each selected AAB \(u\to b\to v\) and each completer \(d\), add the less expensive of the two ABB faces. Their total cost is bounded by \(k p_b h_{uv}\min(p_u r_t(U_u),p_v r_t(U_v))\). Deduplication can only lower the total. The least-cost pure family attains the row inversion expression in the indicated priced order, by independently taking one full middle class of each B pair. This proves the universal inequality after undoing the normalization; \(t=0\) is immediate.

**Necessary local defects.** Write \(P\ge k\) and \(M=M_{\rm AAB}+M_{\rm ABB}\). For an AAB face \(f=(u,b,v)\) of positive weight let
\[
 e_f=k h_{uv}\min\{r_t(U_u)/p_v,\;r_t(U_v)/p_u\}.
\]
In a strict violation of the \(P M\) bound there must be positive AAB replacement excess, quantitatively
\[
 \sum_{\rm AAB}p_f(e_f-P)_+
 >
 (P-k)M_{\rm ABB}+\sum_{\rm AAB}p_f(P-e_f)_+ .
\]
The same holds with the parts interchanged. In particular each part contains a selected path \(u\to b\to v\) with \(e_f>P\). Such a path obeys both \(p_u<(k/P)\min(U_v,t)\) and \(p_v<(k/P)\,h_{uv}r_t(U_u)\). The first uses \(h_{uv}\le U_v\) and \(h_{uv}r_t(U_v)\le\min(U_v,t)\). For globally equal weights and \(P=8\), each part must therefore have a selected path with at least four distinct completing vertices. These statements constrain the geometry and mass of a putative violation; they do not assert that every mixed family satisfies the unmodified \(P M\) bound.
