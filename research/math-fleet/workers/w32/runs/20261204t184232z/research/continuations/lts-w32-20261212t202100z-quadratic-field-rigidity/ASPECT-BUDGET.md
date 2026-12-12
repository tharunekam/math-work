# Aspect-ratio-free large-discriminant obstruction

Research only. This sharpens the width-sensitive divisor budget to cover arbitrary physical aspect ratios of the full two-parity rectangles in x^2+d y^2. Write L=2M-1, W={e|d:e+d/e<=L}, w=|W|, n=MH. Let C be the exact number of colliding unordered pairs of distinct positive absolute displacement alphabet entries. As before every collision across layers j<k has u v=d t, t=(k-j)(k+j-1), u<v, u+v<=L, with unique e=gcd(u,d) in W and u=e a, v=(d/e)b, ab=t.

Counting by layer pairs gave C<=w (sum_{r<=2H} tau(r))^2 <=4w H^2(1+ln(2H))^2. The complementary count starts from e and a,b. Since u,v<=L, a<=floor(L/e), b<=floor(L e/d). For each e,a,b, at most tau(ab) layer pairs (j,k) can have (k-j)(k+j-1)=ab: a positive divisor r=k-j determines s=(ab)/r=k+j-1 and then j=(s-r+1)/2,k=(s+r+1)/2. Some choices fail integrality, positivity, parity or height, which only reduces actual pairs. Dropping the gcd, parity and u+v tests is an upper count, not a claim of existence. Since tau(ab)<=tau(a)tau(b),

  C <= sum_{e in W} T(floor(L/e)) T(floor(L e/d)),
  T(X)=sum_{r<=X} tau(r) <= X(1+ln X) for integer X>=1.

Every e in W gives positive floor bounds <=L. Therefore C<= w L^2/d (1+ln L)^2 <=4w M^2/d (1+ln(2M))^2. Combine the two upper bounds by min(A,B)<=sqrt(A B) to obtain

  C <= 4w (MH)/sqrt(d) (1+ln(2H))(1+ln(2M)),
  K >= n-C >= n[1-4w/sqrt(d) (1+ln(2H))(1+ln(2M))].

This holds for every M,H without physical aspect assumptions. For arbitrary balanced masks of size n' in the same parity rectangles, K>=ceil(n'/4)-C by the pinned absolute displacement argument. In particular if n'>=delta MH with fixed delta>0, and w log^2(2MH)/sqrt(d)->0, every such mask has a linear palette lower bound. The obstruction also allows delta shrinking provided w log^2(2MH)/sqrt(d)=o(delta).

Since w<=tau(d)=d^{o(1)}, if d >= (log(2MH))^{4+eta} for a fixed eta>0, d->infinity, the full rectangles satisfy K=(1-o(1))MH uniformly over aspect ratio. Indeed choose epsilon>0 with (4+eta)(1/2-epsilon)>2, bound tau(d)<=d^epsilon eventually, then d^{-1/2+epsilon} log^2(2MH)->0. This shows simply increasing the discriminant beyond a polylogarithmic threshold cannot solve the target via these rectangular parity masks. It does not rule out all varying forms, arbitrary height masks with small density, or d below this threshold.

Exact integer caps T(floor(L/e))T(floor(L e/d)) are compared to the already enumerated actual collision counts in all sixteen full test rows. This is a further review of the argument, not new mixed-edge enumeration. Distinct actual labels cannot be inferred from necessary factor allocations. The previous Python replay independently reproduced the full and sparse palettes.

Source aspect-budget.js, results aspect-budget-results.json. The logarithmic cap is just an analytic consequence of the integer caps; floating point is used only to print the displayed upper envelope, not determine any attained label.
