# The sharp complex-place product-image inequality

Let \(U,V\subset\mathbb C^2\) be bounded Lebesgue-measurable masks. Write \(D\) for the image of all cross differences under \((z,w)\mapsto zw\), write \(|U|,|V|\) for real four-dimensional volume, and use complex-plane Lebesgue outer area \(|D|^*\). Then
\[
 |D|^*\ \ge\ \frac6\pi \sqrt{|U|\,|V|}.
 \tag{1}
\]
The constant is sharp even for equal centered convex masks. The inequality allows unequal, disconnected masks and arbitrary correlation between the two complex coordinates.

## Fiber reduction

Inner compact approximation suffices, since shrinking either mask shrinks its output. Assume both masks compact with positive volume. The output is compact. Let \(U_z=\{w:(z,w)\in U\}\), and define \(V_u\) in the same way. For \(s,t>0\) set
\[
 E_s=\{z: |U_z|>\pi s^2\},\quad F_t=\{u:|V_u|>\pi t^2\},
 \qquad A(s)=\sqrt{|E_s|/\pi},\quad B(t)=\sqrt{|F_t|/\pi}.
\]
Section measures are measurable by Fubini. For \(z\in E_s\) and \(u\in F_t\), the image contains \((z-u)(U_z-V_u)\). Planar Brunn–Minkowski for these nonempty compact fibers gives
\[
 |D|\ \ge\ \pi |z-u|^2(s+t)^2.
\]
Put \(M=\sqrt{|D|/\pi}\). Thus every difference in \(E_s-F_t\) belongs to the disk of radius \(M/(s+t)\). Applying planar Brunn–Minkowski again, using compact inner approximations to the two level sets, gives
\[
 (A(s)+B(t))(s+t)\le M\qquad (A(s)B(t)>0).
 \tag{2}
\]

Define two radial profiles in the positive quadrant by
\[
 S_U=\{(r,s):r,s>0,\ r<A(s)\},\qquad
 S_V=\{(r,s):r,s>0,\ r<B(s)\}.
\]
Each is closed under decreasing both positive coordinates. By (2),
\[
 (r+r')(s+s')\le M
 \quad ((r,s)\in S_U,\ (r',s')\in S_V).
 \tag{3}
\]
Full rotations of \(S_U\) in the two complex coordinates preserve the original volume. Indeed, by integrating the levels of \(|U_z|\),
\[
 4\pi^2\iint_{S_U}rs\,dr\,ds
 =2\pi^2\int_0^\infty s A(s)^2\,ds
 =\int_{\mathbb C}|U_z|\,dz=|U|.
 \tag{4}
\]
The same identity holds for \(V\).

## Radial integration

Parametrize \(r=x e^v,\ s=x e^{-v}\) for \(x>0,\ v\in\mathbb R\). The absolute Jacobian is \(2x\). In each ray the allowable \(x\) form an initial interval of length \(f(v)\) for \(S_U\) and \(g(v)\) for \(S_V\). These lengths are measurable by integration of the indicator and endpoints do not affect (4). It follows that
\[
 |U|=2\pi^2\int_{\mathbb R}f(v)^4\,dv,\qquad
 |V|=2\pi^2\int_{\mathbb R}g(v)^4\,dv.
\]
For \(f(v)g(w)>0\), taking limits to the two endpoints in (3) gives
\[
 M\ge f(v)^2+g(w)^2+2f(v)g(w)\cosh(v-w)
 \ge 4 f(v)g(w)\cosh^2((v-w)/2).
\]
The resulting product bound also holds when either factor vanishes. Define \(F(v)=f(v)^4,\ G(w)=g(-w)^4\), and \(H(v)=(M^2/16)\operatorname{sech}^4 v\). Then
\[
 \sqrt{F(v)G(w)}\le H((v+w)/2).
\]
The one-dimensional Prékopa–Leindler inequality gives
\(\sqrt{\int F\int G}\le\int H=M^2/12\), since the substitution \(y=\tanh v\) gives \(\int_{\mathbb R}\operatorname{sech}^4v\,dv=4/3\). Thus \(\sqrt{|U|\,|V|}\le\pi^2 M^2/6=\pi |D|/6\), proving (1).

Primary reference for the integral inequality is H. J. Brascamp and E. H. Lieb, *On extensions of the Brunn–Minkowski and Prékopa–Leindler theorems, including inequalities for log concave functions, and with an application to the diffusion equation*, J. Functional Analysis 22 (1976), 366–389. https://doi.org/10.1016/0022-1236(76)90004-5

## Equality and products of places

Take \(U=V=\{(z,w):|z|+|w|\le1\}\). Direct polar integration gives \(4\pi^2\int_0^1 r\int_0^{1-r}s\,ds\,dr=\pi^2/6\). Its difference body has \(|z|+|w|\le2\), so its output is contained in the unit disk. Every \(a e^{i\theta}\) with \(0\le a\le1\) is realized by \(z=\sqrt a,\ w=e^{i\theta}\sqrt a\), using the difference of \((z/2,w/2)\) and \((-z/2,-w/2)\). Hence \(|D|=\pi\).

In a quadratic number-field extension, write \(r\) for real base places becoming complex, \(s\) for split real base places and \(c\) for complex base places. A complex base completion has the algebra \(\mathbb C\times\mathbb C\), with its norm equal to the product just treated. Applying the continuous tensorization proved in companion blob 40842b85cafd27e3f402fa2925a2a7262ce6bd19 gives
\[
 |\mathcal Q(U-V)|^*\ge (4/\pi)^r(6/\pi)^c\sqrt{|U|\,|V|}.
\]
Its sharp continuous constant is attained by equal products of the real-place extremizers and the complex bodies above. The disjoint finite construction can instead take opposite physical half-windows. Its arithmetic count requires a separate argument about realized norm elements. Neither (1) nor its product form by itself supplies a lower bound for the number of points in a discrete palette.

This is an ordinary mathematical proof.