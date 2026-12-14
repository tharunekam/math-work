# Omitted-set residue obstruction and affine quadruple design

Lower strand only. Use the preceding omitted-set shadow theorem and pair-normalized chord, with q=r+t, t>=2, and the same active-factor assumptions. Let H be the marked t-sets and for each (t-1)-face F let d_F be its multiplicity. Put U=# uncovered faces, D=sum (d_F-1)_+, N=choose(q,t-1), so tm=N-U+D.

## All-rank weighted local residue obstruction
For an i-set A, 0<=i<=t-2, let U_A,D_A denote the uncovered and excess totals restricted to faces containing A. Write N_i=choose(q-i,t-1-i), s=t-i, and m_A=# marked blocks containing A. Double-count incidences to get s m_A=N_i-U_A+D_A. Thus U_A-D_A is congruent to N_i modulo s. Put rho_i=N_i mod s, sigma_i=(-N_i) mod s, both in [0,s-1]. For any X,Y>=0,
  X U_A + Y D_A >= min(X rho_i,Y sigma_i).
Indeed if U_A>=D_A then U_A>=U_A-D_A>=rho_i; otherwise D_A>=D_A-U_A>=sigma_i. Summation over A counts every face exactly choose(t-1,i) times, hence
  choose(t-1,i)(X U+Y D) >= choose(q,i) min(X rho_i,Y sigma_i).
In particular the unweighted defect U+D is bounded below by the ceiling of the maximum of these normalized residues. For t=3,i=1 this recovers the even-fibre q/2 defect obstruction. It generalizes simultaneously to every lower face dimension, with no Steiner existence assumption.

The preceding pair-chord theorem gives normalized score increment Delta S<=m L-D P2, where A=(f_t-f_0)/t, B=g_1-g_0, K2=(g_(t+1)-g_0-(t+1)B)/choose(t+1,2), R=(r-1)/2, u=q-t+1, L=-f_0+(q-t)(t A+R B), P2=u A-R u K2/2. If L>0 and P2>L/t, set X=L/t,Y=P2-X. Substitution gives
  Delta S <= N L/t - max_i [choose(q,i)/choose(t-1,i) min(X rho_i,Y sigma_i)].
This is a restricted construction-family score envelope, not an upper bound on unrestricted Turan density. The weighted defect correction is strictly positive whenever a residue is nonzero and X,Y>0. For example q=9,t=4, i=2 gives U+D>=12.

## Explicit infinite family, t=4
For q=2^a, a>=3, label the fibres by F_2^a. Mark every four-set with xor zero. Any distinct triple x,y,z extends uniquely by x+y+z, which differs from x,y,z (otherwise two of them coincide). This is S(3,4,q). There are m=choose(q,3)/4 blocks, no overlapping triple faces, and every five-set contains at most one block. Thus n_4=choose(q,4)-m, b_1=m(q-4), b_0=choose(q,5)-b_1, other histogram entries zero. The all-rank shadow integral and recursive completion therefore give explicit rational lower constructions at r=q-4 and, by the existing capacity join, larger k. At any pinned positive integer rates satisfying L>0 and P2>L/4, the previous strict Steiner criterion gives global optimality over ALL omitted-quadruple families: for equality U=D=0 is necessary, and every Steiner system attains the same score.

For q=8 (r=4) and q=16 (r=12), selected mandatory missing profile (r-1,1) only, two coordinate sweeps of integer rates initialized by support rates 4^(r-support) and 2^(r-support) respectively. Directed 65-digit integer intervals certify 50-digit floors 51878198622086753297331680605801254659375569099288 and 68015093338607387941778302045905274988933720932329. At both rate configurations L>0, P2>0, L-4 P2<0, so both are global restricted optima, strictly above empty and full precoverage at identical rates. q=8 has 14 blocks, q=16 has 140. The exploratory grid and two sweeps were executed locally; the accompanying replay reconstructs the selected initial rates, sweeps, witnesses, exact directed scores, coefficient signs and residue checks. No claim of full-catalogue improvement or unrestricted optimality. The registered root remains IN_PROGRESS; no new kernel credit for this theorem.
