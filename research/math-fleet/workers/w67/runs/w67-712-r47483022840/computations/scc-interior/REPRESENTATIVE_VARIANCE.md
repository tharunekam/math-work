# Quantitative representative sampling and deletion of source sets

Fix a finite weighted bipartite tournament and its selected square cover. Put \(P=3D_t+8M\). For same-part vertices \(u,v\), let \(W_{uv}\) be the mass of opposite vertices pointing to exactly one of \(u,v\), and \(M_{uv}=\sum_{\{u,v,b\}\in\mathcal F}p_b\). Both quantities have units of mass.

## Representative sampling, with no stationarity assumption

Partition each part into groups (singletons are allowed). Independently in each group \(G\) of mass \(s_G\), retain one representative \(u\) with probability \(p_u/s_G\) and give it mass \(s_G\). Use the induced orientations and selected faces. Every surviving square is covered. The total mass remains exactly \(L\). For the resulting score \(P'\),
\[
 \mathbb E P' \le P+
 \sum_{\substack{u<v\\\text{in the same group}}}
 p_u p_v(3W_{uv}-8M_{uv}).
\tag{1}
\]
In particular there is a single selection with score at most the right hand side. Conversely any lower bound on the score of **every** representative selection applies to that right hand side.

A selected face with all its vertices in distinct groups has expected cost equal to its original weight by independence. A face containing two same-group vertices disappears. Its contribution to \(M-\mathbb EM'\) is counted exactly once by \(p_u p_v M_{uv}\). For the deficit, condition on the chosen vertex in its own group. An opposite group \(G\) contributes either \(s_G\) or zero to its outgoing mass, with expectation \(z_G\), the original outgoing mass into \(G\). Independent groups give total variance \(\sum_G z_G(s_G-z_G)\). For a random variable \(X\) of finite support,
\[
 \mathbb E X_+^2 \le (\mathbb E X)_+^2+\operatorname{Var}(X).
\]
Indeed \(X^2-X_+^2=(-X)_+^2\) is convex. Apply this to \(X=t-U'_v\). Weight the conditional inequalities by \(p_v\). Within each group \(z_G(s_G-z_G)\) counts each pair of distinguished original vertices with factor \(p_u p_v\). Summing gives the first term in (1).

For example, preserve B with \(B\ge t\) and group the AAB sources so every group containing such a source has total mass at least \(\alpha t\), where \(0\le K=8\alpha\le6\). Every realization has source floor \(\alpha t\), whence
\[
 P+\sum_{u<v\ {\rm in\ one\ A\ group}}p_up_v(3W_{uv}-8M_{uv})
 \ \ge\ t^3(K/2-K^2/36).
\]
A source-free group need not have the floor. Taking \(\alpha=3/4\) permits at most \(t^3\) total correction while still obtaining \(P\ge t^3\). In particular identical-neighbour groups have \(W_{uv}=0\), recovering exact one-sided twin reduction. Formula (1) also transfers any applicable finite-support result to approximately identical classes, with a correction depending explicitly on the pair disagreements and the selected faces.

A different sampling operation rounds each distinct AAB source of mass \(p_u<\alpha t\) independently to mass \(\alpha t\) with probability \(p_u/(\alpha t)\), else zero; all other atoms keep their original mass. The opposite mass \(B\ge t\) is fixed, so every resulting graph still has the same left target \(t^3\). All face costs have their original expectation. The same variance proof gives
\[
 P+3\sum_{\text{low AAB sources }u}p_u(\alpha t-p_u)(B-U_u)
 \ \ge t^3(K/2-K^2/36).
\tag{2}
\]
At any strict violation and \(\alpha=3/4\), the source-weighted incoming statistic in (2) exceeds \(t^3/3\).

## Stationary deletion and increase

At an unrestricted positive stationary minimum with \(L>t\), suppose a set of A vertices loses masses \(d_u\in[0,p_u]\). Write \(x=\sum d_u\) and \(z_b=\sum_{b\to u}d_u\). The score change at the original threshold satisfies
\[
 P_{\rm after}-P \le 3x\sum_{b:U_b<t+x}p_b z_b \le 3 B x^2.
\tag{3}
\]
Indeed the linear term vanishes by coordinate stationarity. The B deficit remainder is at most \(3\sum_{b:U_b<t+x}p_b z_b^2\), because the positive-part square has quadratic remainder at most the squared displacement and is unchanged when \(U_b\ge t+x\). The remaining quadratic term is \(8\sum_{u<v}d_ud_vM_{uv}\). The same-part swap inequality \(8M_{uv}\le3\sum_{b:U_b\le t,\ b\ {\rm distinguishes}\ u,v}p_b\) follows by adding the score changes under small opposite perturbations \((+h,-h)\) and \((-h,+h)\); at a wall \(U_b=t\) only one direction has a quadratic residual. Thus the last term is at most \(3\sum_{b:U_b\le t}p_b z_b(x-z_b)\). Adding gives (3). The analogous increase with \(d_u\ge0\) has the same upper bound restricted to \(U_b\le t\), since the convex curvature can only occur before crossing the threshold.

For a stationary strict violation, deleting all AAB sources lighter than \(3t/4\) leaves score at least \(2t^3\). Hence their total mass \(x\) and the corresponding \(z_b\) must satisfy \(3x\sum_{b:U_b<t+x}p_b z_b>t^3\). In the unique-light-source case let \(p_u=x\); then \(x<(9-3\sqrt5)t/8\), or else every source has the one-part floor. Formula (3) implies
\[
 \sum_{b\to u,\ U_b<t+x}p_b > t^3/(3x^2)
 > 64 t/[3(9-3\sqrt5)^2] >4t .
\]
Thus if the opposite mass is at most \(4t\), at least two AAB sources must be below \(3t/4\) at any such stationary counterexample. All statements have their part-swapped versions.
