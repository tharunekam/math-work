# Square full-pole normalization and obstructions to a common half-plane proof

Let $k=m=n\ge2$, $Y=kC$, $F(u)=E e^{uY}$, and $L=2k-1$. Write $w=(1-u)^{-1}$, so $|u|<1$ is equivalent to $\Re w>1/2$. In the [square terminal recurrence](../square-terminal.md) let $H(w)=\sum_{d=0}^{k-1}P_{k-1,d}(w)$, so that $F(u)=p_0 w^L H(w)$ with $p_0=(k-1)!/k^{k-1}$. The following results identify what the full-pole normalization can represent and exhibit exact obstacles to scalar and multivariate stability arguments. They leave the square nonvanishing conjecture open.

## A positive complementary law in the Cayley coordinate

Include zero-reward holdings along the original death trajectory. Exactly $k-1$ finite stage exits and $k$ particle deaths occur before the infinite terminal stage has emptied. Conditional on the discrete trajectory there are thus exactly $L$ independent standard exponential marks $E_r$ and scales $\alpha_r\in[0,1]$. The true cost is $Y=\sum_r\alpha_r E_r$. Define $T=\sum_r(1-\alpha_r)E_r$ on this very same trajectory. Then $Y+T=\sum_r E_r$ has the Gamma$(L,1)$ law, and algebra gives
$$
 \frac{H(1+t)}{H(1)}
   =(1+t)^{-L}F\left(\frac{t}{1+t}\right)
   =E e^{-tT}.
$$
For real $t\ge0$ this is an identity of positive trajectory transforms. Each conditional factor is precisely $1/[1+(1-\alpha_r)t]$. Rational continuation extends it to $\Re t>-1$, where the positive Laplace integral of $T$ also converges. In particular square H3 is equivalent to nonvanishing of this specific positive Laplace transform for $\Re t>-1/2$. The shared marks in the construction are essential.

In the original $u$ coordinate the normalized function $S(u)=(1-u)^LF(u)$ cannot be a positive residual MGF, even locally about zero. Such a representation would imply, by uniqueness of MGFs locally, that $Y$ is distributed as a sum of an independent Gamma$(L,1)$ and the proposed residual. The residual must be nonnegative because $Y\ge0$ and the independent Gamma law assigns positive mass to every interval $(0,\epsilon)$. Hence $S(-s)\le1$ for real $s\ge0$. In fact the [physical leading coefficient](../exterior-zero-free.md) gives $S(-s)\sim(k!/k^k)s^{k-1}$ as $s\to\infty$. The same contradiction excludes any independent positive-Gamma shape greater than $k$, whereas Gamma shape $k$ is attained by the independent column minima.

## The actual scalar cannot remain in a fixed argument sector

At $w=1$ the exact logarithmic derivative is
$$
 -H'(1)/H(1)=E T=\Delta_k=2k-1-k\sum_{j=1}^k j^{-2}
                     \sim(2-\pi^2/6)k .
$$
For a direct evaluation, a tag born at stage $b$ reaches stage $i\ge b$ with probability $(k-i+1)/(k-b+1)$; its mean occupied time there given arrival is $1/(k-i+1)$, including the final stage. The normalized reward rate is $k/i$. Thus $EY/k=\sum_{1\le i,j\le k,\ i+j>k}1/(ij)$. Its increment from $k-1$ is $1/k^2$, since the new two outer edges contribute $2H_{k-1}^{(1)}/k+1/k^2$ and the removed diagonal $i+j=k$ contributes $2H_{k-1}^{(1)}/k$. This gives the formula.

If $H$ mapped $\Re w>1/2$ to the open right half-plane, Schwarz–Pick there would give $|H'(1)|/H(1)\le2$. Indeed $w\mapsto1-1/w$ maps that half-plane to the unit disk, sending $1$ to zero with derivative one. Normalize the target by $y\mapsto(y-H(1))/(y+H(1))$ and apply Schwarz's lemma at zero. But $\Delta_6=1231/600>2$ and $\Delta_k$ is strictly increasing: $\Delta_{k+1}-\Delta_k=2-\sum_{j\le k}j^{-2}-1/(k+1)>0$ follows from $\sum_{j\le k}j^{-2}\le2-1/k$. Conjugate symmetry and $H(1)>0$ also exclude any rotated fixed half-plane through the origin. Rank five already fails by direct substitution in the terminal recurrence:
$$
 H(1/2+i)=\frac{-252444014231-4401364886208i}{329502265625}.
$$
Its negative real part persists for some nearby points inside the required open half-plane.

More generally suppose the square unit disk is zero-free and choose the analytic logarithm of $H$ on $\Re w>1/2$ real at one. If its imaginary part has finite absolute supremum $B$, then the holomorphic power $H^{\pi/(2B')}$ maps into the open right half-plane for every $B'>B$. Applying the same derivative estimate and taking a limit gives
$$
 \sup_{\Re w>1/2}|\Im\log H(w)|\ge\pi\Delta_k/4 .
$$
Thus a zero-free scalar must acquire argument variation of order $k$. This obstruction concerns one actual square transfer at a time rather than variations across board parameters.

## Marking the number of deaths does not preserve half-plane stability

At rank three, with a new mark $s$, the numerator of $\sum_{d=0}^2P_{2,d}(w)s^d$ after multiplication by $w^2(w+3)$ is
$$
 w^2(w+3)+(4w+3)ws+(4w+3)s^2.
$$
Take $w=3/2+10i$ and $s=(141-1105i)/164$. Here $4w+3=(5+4i)^2$ and $s=-w/2-3iw/[2(5+4i)]$, an exact quadratic root. The physical $u=1-1/w$ is strictly in the conjectured disk, and $\Re s>0$. Consequently the bivariate terminal generator does not have right-half-plane stability even at this rank. Its evaluation at the actual mark $s=1$ is unaffected.

## Infinite divisibility of the complement cannot certify the disk

At rank ten, the [exact Routh certificate](../halfplane-obstruction.md) puts two uncanceled physical zeros at $\Re u<1$, so $H$ has complex zeros with $\Re w>0$. All its real positive arguments have $H(w)>0$, and all poles of $H$ lie at nonpositive real $w$ by the square terminal recurrence. No exponential tilt of $T$ can be infinitely divisible. To see this, an infinitely divisible positive law would make its log-Laplace derivative with negative sign completely monotone, by the Lévy–Khintchine representation for nonnegative laws. Thus $J(w)=-H'(w)/H(w)$ would be completely monotone on a whole right ray. Choose a sufficiently large real $a$ on that ray that a fixed nonreal zero $w_*$ with $\Re w_*>0$ satisfies $|a-w_*|<a$. The Taylor coefficients of $J(a-z)$ at zero would be nonnegative, while its radius of convergence is at most $|a-w_*|<a$ because a logarithmic derivative has a genuine pole at every zero. There is no singularity at a positive real $z<a$ since $a-z>0$. This contradicts Pringsheim's theorem for a power series with nonnegative coefficients and finite radius. The certified zeros here are outside the physical unit disk, so this tests the proposed infinitely divisible representation without deciding H3.
