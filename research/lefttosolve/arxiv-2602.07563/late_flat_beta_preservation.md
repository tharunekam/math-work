# Uniform physical nonvanishing for a constant-price suffix with arbitrary incoming data

Let the terminal gap be the positive integer \(g=m-k\), the suffix length be \(b=k-J\), and its common price be \(a\). Suppose a nonzero incoming survivor polynomial \(E(y)\) of degree \(d\le b\) has all its zeros outside \(|y|\le h\). If \(|a|<1/4\) and \(|a/(1-a)|/h\le1/10\), then the physical output of the constant-price suffix is nonzero. This holds for every \(g\) and requires no bound on the coefficients or normalization of \(E\).

In particular \(h=1/3\) and \(|a|\le1/50\) work. A genuinely varying matching prefix of length \(J=\lfloor m/48\rfloor\), followed by the constant terminal price \(a=mu/k\), is covered whenever the marked prefix estimate gives \(h=1/3\), \(J\le k-J\), and \(|mu/k|\le1/50\). This includes a fixed disk on all nearly saturated rectangles for this flattened model. The genuine physical suffix has stage prices \(a n/(n-k+j)\).

## The diagonal beta test

Write \(\alpha=1-a\), \(x=g/\alpha\), and \(c=b+x\). In the exact flat suffix formula change the variable from \(q\) to \(t=1-q\). The scalar prefactor is nonzero. On dividing the integral by \(B(b,x)\ne0\) we have the beta functional
\[
 \mathcal B(P)=B(b,x)^{-1}\int_0^1 t^{b-1}(1-t)^{x-1}P(t)\,dt,
 \qquad \Re x>0.
\]
The physical output is proportional to \(\mathcal B((1-a+a t)E((a/\alpha)t))\). With \(E(y)=E(0)\prod_{i=1}^d(1-y/\lambda_i)\), put \(z_i=-a/(\alpha\lambda_i)\). Apart from \(E(0)\), the last expression is symmetric and multiaffine in the \(z_i\). Its diagonal is
\[
 D(z)=(1-a)Y(z)+a\mathcal B\{t(1+zt)^d\},\qquad Y(z)=\mathcal B\{(1+zt)^d\}.
\]
The elementary coefficients \([z^h]Y={d\choose h}(b)_h/(c)_h\) give by direct adjacent-coefficient comparison
\[
 z(1+z)Y''+[c+(b+1-d)z]Y'-dbY=0.
\]
Let \(W=Y'/Y=\sum_{h\ge0}w_hz^h\) near 0. Then \(w_0=db/c\), and for \(h\ge1\)
\[
 (c+h)w_h=-(b+h-d)w_{h-1}-[z^{h-1}]W^2-[z^{h-2}]W^2.
\]
Here negative indices have coefficient zero. Since \(d\le b\) and \(\Re c\ge b\), \(|b+h-d|/|c+h|\le1\) and \(1/|c+h|\le1/b\). For \(r=1/10\), \(d>0\), and \(X_N=d^{-1}\sum_{h=0}^{N}|w_h|r^h\), convolution therefore yields
\[
 X_N\le1+rX_{N-1}+(d/b)r(1+r)X_{N-1}^2.
\]
The right side at \(X_{N-1}=2\) is at most \(1.64\). Thus the series converges absolutely on the closed disk with \(|W|\le2d\). Integrating the convergent series and exponentiating produces \(Y\) on that disk, so it has no zeros there. For \(d=0\) the same conclusion holds with \(W=0\).

Integration of the derivative of \(t^b(1-t)^x(1+zt)^d\) gives
\[
 (c+d)\mathcal B\{t(1+zt)^d\}= bY+(1+z)Y'.
\]
Consequently the second beta moment divided by \(Y\) has modulus at most \((b+2.2d)/(b+d)\le1.6\) when \(|z|\le1/10\). It follows that \(|D/Y-1|\le2.6|a|<1\).

For completeness, polarization preserves the established disk. For a symmetric multiaffine polynomial of \(s\) variables whose diagonal is \(P(z)\), fixing one argument at \(w\) leaves diagonal \(P(z)+(w-z)P'(z)/s\). If \(P\) has no zeros in \(|z|<R\), then all \((z-\lambda)^{-1}\) of its roots, with zeros appended for missing degrees, belong to the convex disk \(\{v: |zv-1|\ge R|v|\}\) for \(|z|<R\). Their average is therefore distinct from \((z-w)^{-1}\) for \(|w|<R\). The value at \(w=z\) is immediate. This proves nonvanishing of the new diagonal throughout the open disk and can be iterated. Use a slightly larger diagonal disk by compactness of \(|z|\le1/10\) and finiteness of the roots of \(D\). This includes even the closed boundary in the announced result.
