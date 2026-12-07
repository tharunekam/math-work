# Flat and atomic tangent measures at the same centers

Write μ for the ordinary totient measure. For x in (0,1), h>0, let T_(x,h)μ be the measure on the real line with (T_(x,h)μ)(I)=μ(x+hI). There is a dense Gδ set in (0,1) where all the following hold.

1. On a sequence h→0, the unscaled physical densities tend to infinity while the normalized blow-ups converge vaguely to Lebesgue measure. More precisely, there are positive c_h with c_h/h→∞ and (T_(x,h)μ)/c_h → Lebesgue measure.
2. For every real a, the unit atom at a is also a vague limit with positive normalizations c_h and c_h/h→∞.
3. Along another sequence the measures (T_(x,h)μ)/h converge vaguely to zero.

In particular, an ordinary flat tangent shape by itself does not force a finite positive derivative for this measure, even when the shape is known on all fixed compact test windows. A finite positive derivative would require the Lebesgue limit with the specific linear normalization on every sequence. The three properties above hold together at Baire-generic centers, a set of full local packing dimension. This assertion gives no Hausdorff lower bound on the centers of all three properties.

## Flat windows near each fixed Euler product

Fix z=φ(b)/b in (0,1) for a squarefree b. Tenenbaum and Toulmonde present the local estimates of Toulmonde at fixed Euler products in §1.1 and the endpoint expansion in Theorem 1.2 of "Sur le comportement local de la répartition de l'indicatrice d'Euler", https://doi.org/10.7169/facm/1229442631. Together they give for this fixed z, as u→0,

    F(z)−F(z−u)=A_z/log(z/u)+O_z(1/log³(z/u)),  A_z=e^(−γ)K(z)>0.

The vanishing second coefficient is used in this convenient error estimate. The error of the transfer from the endpoint is smaller than every inverse power of the logarithm. They also give F(z+u)−F(z)=o_z(1/log(z/u)). Fixing z first ensures that its denominator satisfies the transfer's height restriction when u becomes small.

Take y=z−v, L=log(z/v), h=v/sqrt(L). For fixed a<b and large L, y+ha and y+hb are both to the left of z. Put H(s)=1/log(z/s). Then H'(s)=1/[s log²(z/s)]. Throughout s between v−hb and v−ha the derivative is (1+o(1))/(v L²). Therefore

    μ((y+ha,y+hb])= (b−a) A_z h/(v L²)(1+o(1)).

Indeed the O_z(L^(-3)) errors are negligible compared with h/(vL²)=L^(-5/2). This estimate holds simultaneously on every prescribed finite set of such intervals. The mass normalization c=A_z h/(vL²) satisfies c/h→∞.

## Atoms at translated positions

Fix a∈ℝ and use y=z−ah. Take c=A_z/log(z/h). For fixed b<d with neither endpoint equal to a, μ(y+h(b,d])/c tends to 1 if b<a<d and to 0 otherwise. To see this, the left mass up to z at either positive constant multiple of h is (1+o(1))c while the right mass to any fixed multiple of h is o(c). Subtraction gives o(c) on compact intervals wholly to the left, and the right bound covers intervals wholly to the right. We also have c/h→∞.

## Fixed centers by Baire's theorem

For the flat limit, enumerate the bounded rational intervals. For each k form the union over 0<h<1/k and c>kh of centers where all the first k normalized interval masses are within 1/k of their Lebesgue lengths. This is open since μ has continuous CDF; for fixed h,c every translated interval mass is continuous in the center. It is dense since every interior interval contains a fixed Euler anchor z and the flat-window centers y tend to z. The density of the anchors follows by accumulating arbitrarily small Euler factors until their product enters a given interval. Intersect over k and choose radii tending to zero. The rational interval comparisons imply vague convergence by approximation with step functions and the local boundedness supplied by a larger rational interval.

Run the same argument for each rational a with rational test interval endpoints chosen to avoid a. These test intervals determine vague convergence to δ_a; the omitted endpoints have zero limit mass for the approximating step-function partitions. The countable intersection is still a dense Gδ. For an arbitrary real a, take rational a_j→a. For each finite collection of continuous compactly supported tests, δ_(a_j) approaches δ_a. Diagonal choice of the exposed sequences for the rational a_j gives convergence to δ_a with h→0 and c/h→∞. For example fix a countable dense set of compactly supported piecewise linear tests, including a cutoff equal to one on each integer-size compact interval, to pass from the diagonal to all test functions.

Finally the set with a sequence of common symmetric slopes tending to zero is dense Gδ of full Lebesgue measure by singularity and continuity (see proof.md). Along such a sequence of radii u choose h=u/j for the jth term, choosing first μ((x−u,x+u))/u<1/j³ and u<1/j. Then for every fixed R, μ(x+h[-R,R])/h tends to zero. Intersecting with the preceding sets proves all three assertions. A dense Gδ in an interval has full packing dimension locally: packing dimension can be described by countable covers and upper box dimension, and Baire forces at least one of the closures in such a cover to contain a subinterval.

All comparisons concern the ordinary limiting law, not a changed or reweighted measure. This proof does not determine whether a finite positive first derivative occurs elsewhere.

## Earlier W28 result

The W28 manuscript [Affine subsequential tangents](https://api.github.com/repos/tharunekam/math-work/git/blobs/c33108fae473d2adbbe175281f9006035230089f) already obtains some positive finite affine slope comparable to each prescribed positive scale on a dense Gδ. Diagonalizing its scales to infinity gives the flat tangent with diverging physical density in item 1. The present moving-center calculation gives a direct second proof of that item from the ordinary endpoint expansion. The translated point-mass limits in item 2 and their coexistence with the other limits are additional conclusions.

## Relation to earlier W28 work

`attained-microscopic-profile.md` (`a05019f162de5b9e91974e08f2e6277a91431586`) already covers the moving cusp regime used here. Diagonalization in `affine-subsequential-tangents.md` (`c33108fae473d2adbbe175281f9006035230089f`) also gives the diverging-density Lebesgue tangent. The additional simultaneous requirement is the translated Dirac family at the same centres. [Full source comparison](https://github.com/tharunekam/math-work/blob/c00e2856beda5d6ebe7f5583553e138840dec122/PRIORITY.md).
