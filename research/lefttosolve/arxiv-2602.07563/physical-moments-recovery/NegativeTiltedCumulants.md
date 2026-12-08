# Negative Esscher tilts produce cumulants of both signs on the ninth square

Let $Y=9C_9$ for the optimal nine-edge assignment on the $9$ by $9$ unit-rate exponential board. Under the law tilted by the density $e^{-LY}/\mathbb E e^{-LY}$, **infinitely many positive integer cumulant orders have negative cumulant and infinitely many have positive cumulant for every real $L\ge25$**. By comparison, the physically unweighted law obeys Wästlund's positive two-sided cumulant bounds at every order. The all-order assertion is about the probability law of $Y$; multiplication by a positive constant preserves every cumulant sign.

Write $z=c+iv$ with $v>0$ for the unique upper-half-plane numerator zero with $c<1$. The complete multiplicity and its real part are certified in [SquareDivisibilityThreshold.md](SquareDivisibilityThreshold.md). Its conjugate gives the only other zero to the left of 1, and all poles are real and at least 1.

For $L\ge0$ consider the open disk $\{u:|u+L|<L+1\}$. These disks are nested and tangent to the vertical line $\Re u=1$. Exact root counts give zero numerator roots in the disk for integer $L=24$ and two for $L=25$, with none on either circle. The transform from the right half-plane to the disk is
$$
 u=-L+(L+1)\frac{1-w}{1+w}
   =\frac{1-(2L+1)w}{1+w}.
$$
The exact checker computes the Routh array of $(1+w)^{36} P(u)$. Its coefficient of degree 36 is $P(-(2L+1))>0$. Thus $L=25$ is the first integer for which the exceptional pair is strictly closer to the tilt center than the nearest positive pole. The radii and nonvanishing boundary conditions have independent significance: the proof below only needs strict inclusion for $L=25$.

Fix $L\ge25$ and let $z+L=\rho e^{i\phi}$. Then $0<\phi<\pi/2$ and $\rho<L+1$. Every other numerator zero shifted by $L$ and every pole shifted by $L$ has modulus at least $L+1$. The logarithm of the tilted transform is $\log F(u-L)-\log F(-L)$. Taking its $p$th Taylor coefficient in the rational zero-pole factorization yields
$$
 \frac{\kappa_p^{(-L)}}{(p-1)!}
  =-2\rho^{-p}\cos(p\phi)+E_p,\qquad
 |E_p|\le 79(L+1)^{-p}.
$$
There are 45 poles and 34 other zeros, counting multiplicities. The error decreases strictly faster than $\rho^{-p}$. If $\phi/(2\pi)$ is irrational, the multiples of $\phi$ are dense modulo $2\pi$ and infinitely often have cosine at least $1/2$ and at most $-1/2$. If the ratio is rational, its finite orbit contains both signs bounded away from zero, and repeats periodically. The two infinite sequences of cumulant signs follow. This argument uses ordinary real moment-generating functions near the origin of each tilted law and does not require that a signed jump measure represent a probability law.

There is a second visible oscillation in the formal logarithmic kernel of the unweighted transform. At side nine every zero has strictly positive real part, with $0.88540649<c<0.88541031$ for the distinguished pair. Hence on the positive real half-line
$$
 K(x)=\sum_{\rm poles}e^{-a x}-\sum_{\rm zeros}e^{-z_jx}
     =-2e^{-cx}\cos(vx)+O(79e^{-x}).
$$
At $x=2\pi j/v$ and $x=(2j+1)\pi/v$ respectively, the signs are opposite for every sufficiently large integer $j$. The oscillation explains the failure of a positive Lévy density while the unweighted cumulants remain strictly positive.

The physical numerator comes from Wästlund’s recurrence. The earliest rank-ten half-plane obstruction and its analytic status are cited in the companion classification. The source here computes the two new tangent-disk counts for the ninth square. [Tangent-disk program](rank_nine_tilt.py) · [Exact Routh sign columns](evidence/rank-nine-tilt.json) · [Wästlund, §4.2](https://arxiv.org/html/2602.07563v1#S4.SS2)

## The first negative order at tilt 50

At $L=50$ the first 1,969 cumulants are strictly positive and the cumulant of order 1,970 is strictly negative. Exact integer comparisons give
$$
-0.072318 \le 51^{1970}\frac{\kappa_{1970}^{(-50)}}{1969!} < -0.072317.
$$
The input generator forms $P(-50+51u)/P(-50)$ from the physical numerator and shifts all 45 denominator factors at the same scale. It clears the resulting fractions with a common positive integer $B$. The C++ program uses integer Newton sums at scale $B^p$, checks the sign at every order starting at one, rejects an intervening zero, and bounds the first negative value by integer floor division.

```sh
g++ -O2 -std=c++17 first_tilted_negative.cpp -lgmpxx -lgmp -o first_tilted_negative
python tilted_cumulant_input.py 50 | ./first_tilted_negative
```

[Physical numerator input generator](tilted_cumulant_input.py) · [Integer recurrence](first_tilted_negative.cpp) · [Exact output](evidence/rank-nine-first-negative.txt)
