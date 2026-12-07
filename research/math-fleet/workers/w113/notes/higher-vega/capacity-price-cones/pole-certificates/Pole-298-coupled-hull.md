# A full-dimensional mixed cone containing all twenty-six sharp original rays

Let \(Q\) be the 49-generator cone of `Pole-298-rank14-moment.md`, normalized to total mass one. Adjoin the 7,267 distinct original C298 generators recorded in `pole-298-coupled-hull.json.gz`, with arbitrary nonnegative mixing coefficients. The resulting normalized hull \(B\) has linear cone rank sixteen. Every weighting in the entire hull admits a sparse half of unordered energy at most \(1/50\). Equality occurs exactly on the eight complete balanced pentagon pieces already identified inside \(Q\). Every physical weighting at total variation distance at most \(1/254400000000\) from \(B\) also satisfies the sparse-half bound, and equality there is possible exactly on complete balanced pentagons.

## Physical pairwise certification

Use the seventeen-outcome law on \(Q\) from `Pole-298-rank14-moment.md`. For each of the new primitive generators \(v_i\), the bridge packet gives a deterministic doubled half \(z_i\) with coordinate sum \(M_i=\sum v_i\) and \(0\le z_i\le2v_i\). In every one of the seventeen outcomes, use that same assigned half. Thus arbitrary mixtures between a new generator and any of the original 49 use genuine physical halves in the same outcome. The verifier recomputes 356,083 mixed positions between these groups and 26,408,278 unordered positions among the additional generators. Every expected deficit coefficient is nonnegative and every additional diagonal is strictly positive. The smallest new normalized diagonal is \(1/19600\). The original 1,225 positions within \(Q\) were checked in the parent packet. Expansion of the actual averaged quadratic energy proves the result; any positive coefficient of a new generator forces strictness through its own squared diagonal. The statement concerns the listed genuine source generators and convex combinations among them.

## Three quantitative deficit estimates

Write \(I=N(15),J=N(10),K=N(13)\). For a normalized original weighting define nonnegative guard values \(\delta=2/5-w(I)\), \(e_1=w(I)-w(J)\) and \(e_2=w(I)-w(K)\), with energy deficit \(\eta=1/50-\beta(w)\). Throughout \(B\),
\[
 \delta^2\le317\eta,\qquad e_1^2\le(833/4)\eta,\qquad e_2^2\le124\eta.
\]
To see this, choose a representation with at most sixteen positive coefficients, using Carathéodory on the normalized cone. Put \(a_i\) for its coefficients and \(D_i>0\) for the new normalized diagonal residuals. For any one of the three linear guards \(\ell\), Cauchy–Schwarz gives the new-ray part a squared cost bounded by \((\sum a_i^2D_i)(\sum\ell(v_i/M_i)^2/D_i)\). For \(\delta\), adjoining the \(Q\)-part contributes a reciprocal cost of 80 by its published moment law. Both other guards vanish on \(Q\). Nonnegative cross coefficients let us use the sum of these available quadratic deficits. Adding the sixteen largest reciprocals attaining each guard gives the exact three stated rational constants. The corresponding scalar estimates apply to every probability representation because a representation with at most sixteen generators exists for each point.

## Transport into a physical thick pentagon

Put \(e=1/40000\), \(g=2e^2/318\) and \(b=1/175\). If \(w\) is within \(g\) of some \(v\in B\) in total variation and \(\beta(w)\ge1/50\), the half-energy transport inequality gives \(\kappa=1/50-\beta(v)\le g/2\le e^2\). The three deficit estimates ensure that \(\delta,e_1,e_2\) of \(v\) are all at most \(e\).

Use the five physical sets \(X,Y,Z,T,H\) of `Pole-298-three-guard-collar.md`; write \(R=1/10+\delta\), \(x=v(X)\), \(y=v(Y)\). The side masses are \(v(Z)=y-e_1\), \(v(T)=x+e_1-e_2\) and \(v(H)=2R+e_2\). An independent subset of \(H\) of mass at least \(R+e_2/2\) can be joined to \(Y\), implying \(x\ge R+e_2/2\). Fill \(J\) as far as possible with \(T\) and complete any shortage. The missing amount is at most \(e_2/2\), and a unit of arbitrary added mass costs at most \(1/2\). Thus \(\beta(v)\le (R+e_1)x+e_2/2\). Since \((1/5-9e)(1/10+2e)+e/2<1/50-e^2\), we get \(x>1/5-9e\). Now \(T\) fills \(J\) completely. Consequently \(x\ge1/5-2(\delta+e_1)-10\kappa\ge1/5-5e\). The original price also gives \(x\le1/5+e\), hence \(y\ge1/5-2e\), \(1/5-3e\le v(Z)\le1/5+3e\), and \(1/5-6e\le v(T)\le1/5+2e\).

The proportional \(T\)-fill to \(J\) bounds total missing \(X,T\) mass by
\[
 U_T=((1/5+2e)/(1/10))((1/10+2e)(1/5+e)-1/50+e^2).
\]
The two independent \(H\)-side fills to \(I\) bound missing \(X,H\) mass by \(U_H=2((1/10+e)(1/5+e)-1/50+e^2)\). Both heavy pairs \(X_b,T_b\) and \(X_b,H_b\) must be completely joined: a chosen missing edge saves at least \(b^2\) versus a filled cost at most \((1/10+2e)(1/5+e)\), leaving less than \(1/50-e^2\).

Averaging over a positive site of \(X\) gives a pivot missing at most \(me\) mass of \(T\) and at most \(20me\) mass of \(H\), where \(m=53/10\), since \((U_T+U_H/20)/(1/5-5e)<me\). Its neighbors in \(H\) include every heavy \(H\)-site, since \(20me<b\). They are independent, anticomplete to all its \(T\)-neighbors, and sufficiently massive to fill \(K\) by \(R+e_2\). Any missing heavy \(H,Z\) edge could be included in this fill at a saving of \(b^2\), giving cost at most \((1/10+2e)(1/5+3e+me)-b^2<1/50-e^2\). So this last heavy pair must be complete too.

Exactly as on the original three-guard slab, the heavy parts \(X_b,T_b,Y,Z_b,H_b\cup\{10\}\) form an actual completely joined five-cycle. Their minimum mass is at least \(29/175\) at \(v\) and at least \(29/175-g>19/115\) at \(w\). The degree-free physical thick-core theorem at **ab193554dc168e53c14ac59281f02310ee8cff73** proves the ambient conclusion with arbitrary other occupied sites.
