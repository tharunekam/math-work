# Complexity of occupied parallel edges in square-free cubes

In a square-free subgraph of \(Q_n\) of density at least \(1/2+\varepsilon\), at least \(\varepsilon n-o(n)\) axes have the following property. At \(\Omega_\varepsilon(\log\log n)\) suitable roots, the choice of a single transverse direction realizes every binary pattern of occupied parallel-edge pairs. The lower bound also applies to families approximating all these flags with fixed small Hamming error.

## A finite inequality for each pair

Use normalized counting measure on the even shore \(E\), and write \(f_i(x)\) for the retained \(i\)-edge indicator at \(x\in E\). Define
\[
 v_{ij}=e_i+e_j,\quad g_{ij}(x)=f_i(x)f_i(x+v_{ij}),\quad
 d_i(j,k)=\mathbb E_x|g_{ij}(x)-g_{ik}(x)|.
\]
The full-square fraction in directions \(i,j\) is \(\rho_{ij}=\mathbb E_x g_{ij}g_{ji}\). For a set \(J\) of axes containing \(i,j\), let \(E_J\) be the even vectors supported on \(J\) and let \(q_i=\mathbb E[f_i\mid E/E_J]\) be row density in the coset. In any graph,
\[
 \mathbb E (2q_i-1)_+(2q_j-1)_+
 \ \le\ \rho_{ij}+\frac12\sum_{k\in J\setminus\{i,j\}}\min\{d_i(j,k),d_j(i,k)\}.       \tag{1}
\]
Taking all axes gives a scalar bound for every single pair with positive excess on both axes.

Assign each third axis \(k\) to the cheaper endpoint in the minimum. Form \(U\) from the span of \(v_{ij}\) and the \(v_{ik}\) assigned to \(i\), and \(V\) from \(v_{ij}\) and the \(v_{jk}\) assigned to \(j\). Their generators together make a tree on \(J\), so \(U+V=E_J\). The flag \(g_{ik}\) is invariant under \(v_{ik}\). Translating \(g_{ij}\) by that vector changes it in \(L^1\) by at most \(2d_i(j,k)\). The generators of \(U\) are independent and the shared generator \(v_{ij}\) leaves its own flag unchanged. A uniform vector uses each generator with probability one half, giving
\[
 \|P_Ug_{ij}-g_{ij}\|_1\le\sum_{k\ {\rm assigned\ to}\ i} d_i(j,k)
\]
for the uniform translation average \(P_U\). The same bound holds at \(j\).

On any coset of \(E_J\), the two functions \(P_Ug_{ij},P_Vg_{ji}\) are independent. A uniform point maps uniformly and surjectively onto the product of its \(U\)- and \(V\)-coset spaces, since \(U+V=E_J\). Each conditional flag mean is unchanged by its projection and is at least \((2q_i-1)_+\) or \((2q_j-1)_+\) by the two-event union bound. For any mean-zero error \(w\) and test in \([0,1]\), their absolute pairing is at most \(\|w\|_1/2\). Telescope the product of the projected flags against the original product, applying this estimate to both errors. This gives (1).

## Both ends must distinguish the same third axis

For a pool \(H\) of size at least \(m\ge3\), put
\[
 \mu_H=\mathbb E_{i\in H}(2\mathbb E f_i-1)_+,\qquad
 \Delta_H=\mathbb E_{\substack{i,j,k\in H\\{\rm distinct}}}
         \min\{d_i(j,k),d_j(i,k)\},\qquad
 \rho_H=\mathbb E_{i\ne j\in H}\rho_{ij}.
\]
For arbitrary graphs (1) implies
\[
 \rho_H+\frac{m-2}{2}\Delta_H\ \ge\
 \frac{\mu_H(m\mu_H-1)_+}{m-1}.                                           \tag{3}
\]
Choose an \(m\)-subset \(J\) of \(H\) uniformly, then the coset of \(E_J\) uniformly. The mean \(\theta\) of the \(b_i=(2q_i-1)_+\) over both choices and a uniform \(i\in J\) satisfies \(\theta\ge\mu_H\). Completing the diagonal gives an average distinct-pair product at least \((m\theta^2-\theta)/(m-1)\), since \(b_i^2\le b_i\). Apply Jensen to the squared mean taken across \(J\) and its coset. For \(m\mu_H\ge1\) this quadratic lower bound is increasing in \(\theta\ge\mu_H\). Otherwise use nonnegativity. The unconditional marginal of each selected distinct triple is uniform on \(H\), giving (2).

When the graph is square-free, \(\mu_H>0\), and \(|H|\ge\max(3,\lceil2/\mu_H\rceil)\), this gives \(\Delta_H\ge\mu_H^3/2\). Indeed take \(m=\max(3,\lceil2/\mu_H\rceil)\), so \(m\mu_H\ge2\) and \((m-1)(m-2)\le4/\mu_H^2\). In particular a fixed positive surplus on a pool of growing size forces a positive fraction of triples on which **both** endpoints change their opposite-pair flag on a positive fraction of roots. This is a direct test on the given graph.

## A finite bound for approximating each row's partner flags

Fix \(0<\gamma<1\), \(m=\max(3,\lceil2/\gamma\rceil)\) and \(\delta=\gamma^2/(16m)\). Let \(H\) be a set of axes with \(2\mathbb E f_i-1\ge\gamma\). Suppose that for each \(i\in H\), all \(g_{ij}\) with \(j\in H\setminus\{i\}\) are within Hamming distance \(\delta\) of one of at most \(K\) Boolean functions chosen for that row. With \(q=\max(2,K^2)\), a square-free graph satisfies
\[
 |H|<q^{q(m-1)+2}.                                                        \tag{2}
\]

Order \(H\) and color an unordered pair by the indices of the approximants at its two endpoints, smaller endpoint first. A pool of the displayed size contains a monochromatic \(m\)-subset \(J\). Indeed successively pick a vertex and keep its largest remaining color class. One can choose \(q(m-1)+1\) vertices this way, at least \(m\) with the same retained color. For \(i<j\) in \(J\), any third \(k\) lies above \(i\) or below \(j\). In the first case \(d_i(j,k)\le2\delta\) by the common lower-endpoint color. In the second \(d_j(i,k)\le2\delta\) by the upper-endpoint color. Thus (1) bounds each expected product by \((m-2)\delta\). On the other hand \(b_i=(2q_i-1)_+\in[0,1]\) has mean at least \(\gamma\). The diagonal estimate used in (2), now for this fixed \(J\) with \(\theta=\mathbb E_{i,x}b_i\ge\gamma\), gives
\[
 \mathbb E_{i\ne j\in J}\mathbb E b_i b_j
 \ge\gamma(m\gamma-1)/(m-1)\ge\gamma^2/2.
\]
The two bounds contradict \((m-2)\delta<\gamma^2/16\).

## Local shattering persists under fixed small errors

For each \(i\), consider any family \(\mathcal C_i\) of Boolean functions on \(E\) of VC dimension at most \(d\). Suppose every \(g_{ij}\) with \(j\in H\setminus\{i\}\) has distance at most \(\delta/2\) to that family. A maximal \(\delta/2\)-packing covers the class. The random-sample and trace-count argument in the companion row translation entropy note bounds an \(h\)-packing of any Boolean class by \([\mathrm e(1+3/h)]^{2d}\). Thus (3) applies with \(K=\lfloor C^{2d}\rfloor\), \(C=\mathrm e(1+6/\delta)\). When \(d\le(\ln\ln n)/(8\ln C)\), the number of high-bias axes admitting these templates for all their partners is at most \(\exp(O_\gamma(\sqrt{\ln n}\ln\ln n))=n^{o(1)}\). The same finite argument works inside any chosen pool with all its within-pool partners approximated.

For the actual families \(\mathcal C_i=\{g_{ij}:j\ne i\}\), this means VC dimension \(\Omega_\gamma(\log\log n)\) on every high-bias axis outside that exceptional set. Density \(p\ge1/2+\varepsilon\) forces at least \(\varepsilon n\) axes with signed bias at least \(\varepsilon\), proving the opening assertion. Shattering here uses the \(n-1\) actual transverse coordinates and requires both parallel \(i\)-edges to be retained. The unrestricted supremum remains open.

## Sharpness and finite replay

The coefficient \(1/2\) in (1) is attained already in a square-free three-cube. List the even vertices as \(0,3,5,6\) in binary-coordinate order. Keep the axis-zero edges at \(0,3,5\) and the axis-one edges at \(0,5,6\). Leave axis two empty. The two flags in directions \(0,1\) have disjoint supports. Both rows have density \(3/4\), and each changes its pair flag on two of the four even roots when the partner becomes axis two. With \(J\) containing all three axes, both sides of (1) equal \(1/4\).

The accompanying integer replay exhausts all assignments of the two relevant rows, all coordinate subsets containing the pair, and all choices of which endpoint receives each remaining coordinate, through \(Q_4\). The other rows never enter (1). This gives 262,672 conditional-surplus bounds and 590,608 projection factorizations, and also checks the stronger absolute difference bound between the projected and original flag products.

The three-axis replay of (2) checks all 4,096 graphs, with a positive lower bound in 422 and exact positive equality in 22.
