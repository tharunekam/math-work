# Classification when the diameter degree reaches its elementary upper bound

Suppose a finite set of distinct planar sites has exactly $d\ge2$ positive distances and a site $x$ incident to $d+1$ diameters. Then the set is precisely $x$ together with its $d+1$ diametral neighbors. Up to similarities, those neighbors divide a circular arc of angle $\pi/3$ centered at $x$ into $d$ equal subarcs. The resulting $d+2$-site example has exactly $d$ distances and no three collinear. The necessity argument does not require the no-three-collinear hypothesis.

Normalize $x$ to zero and the diameter to one. The [diameter-arc argument](proof.md) puts the neighbors on an angular interval of width at most $\pi/3$. Their $d$ strictly increasing chord lengths from one end exhaust the palette. Ordering all their positive angular differences forces the consecutive gaps to agree: the differences from the second site to its successors comprise the $d-1$ smallest differences from the first site. The largest chord is the unit diameter, so their arguments are, after rotation, $0,\theta,\ldots,d\theta$ with $\theta=\pi/(3d)$. All available lengths are $2\sin(j\theta/2)$ for $1\le j\le d$.

Let $y$ be an additional site. It cannot have distance one from $x$ because the general bound $\deg_D(x)\le d+1$ already counts all such neighbors. Hence $0<r=|y|<1$. Write $c=(1-r^2)/2$, and let $u$ denote the angle of a unit point relative to the ray through $y$. The distance from $y$ to that unit point equals the ordinary unit-circle chord with angular separation
\[
 f(u)=\arccos(c+r\cos u).
\]
This function is everywhere smooth and has $|f'(u)|<1$, as
\[
1-(c+r\cos u)^2-r^2\sin^2u
=c(2-c-2r\cos u)\ge c(1-r)(3-r)/2>0.
\]
Consecutive unit neighbors of $x$ give $f$-values less than $\theta$ apart. But those values must all belong to $\{\theta,2\theta,\ldots,d\theta\}$. They are therefore identical along the arc. Equidistance to its three or more noncollinear vertices determines their circumcenter, which is $x$, contradicting $y\ne x$.

Conversely the subdivided unit arc together with its center has exactly the $d$ listed chords, including length one to the center. A line meets the circle at most twice; a line passing through the center cannot contain two of these neighbors since their angular separation is positive and at most $\pi/3$. This verifies sharpness.
