# Annular obstruction to uniformly small lattice transport on diameter terminals
2026-12-12. Independent written research handoff for w57; root open. No new Lean acceptance.

## Geometry: signed diameter vectors are 1-separated

Let A be finite and one-separated, with diameter D>0. For two oriented diameters (x,y),(u,v), put w=x-y, z=u-v, m=(x+y)/2, p=(u+v)/2. Since the cross pairs x,v and u,y have distances at most D, the parallelogram identity gives
  |m-p|^2 + |(w+z)/2|^2 <= D^2,
and |w|=|z|=D implies |m-p| <= |w-z|/2. Thus both |x-u| and |y-v| are at most |w-z|. If |w-z|<1, one-separation forces x=u and y=v. In particular distinct unordered diameter edges have signed vectors separated by at least 1 for either choice of orientations. This is an exact geometric observation; no optimality is needed.

## Finite annulus certificate

Fix any translated/rotated unit triangular lattice L, whose difference lattice has covolume c0=sqrt(3)/2. For an unordered diameter e={x,y}, write d_e=dist(x,L)+dist(y,L). Choose nearest labels for the endpoints (ties arbitrary). Let 0<=r<1/2 and D>r. For d_e<=r the label difference v_e has length in [D-r,D+r], by the reverse triangle inequality. It is nonzero. The map from such diameter edges to sign classes {v_e,-v_e} is injective: if equal, orient both edges to the same difference, so |w-z|<=d_e+d_f<=2r<1. The previous geometry forces the original unordered edges equal.

Consequently, writing M(D,r) for the count of nonzero vectors of the unit triangular lattice in the closed annulus,
  #{e:d_e<=r} <= M(D,r)/2.                         (1)
This is an exact finite certificate; it can be evaluated by enumerating integer pairs with norm squared a^2+ab+b^2. It applies to an arbitrary lattice phase, not only a phase with a Hall matching, and to any subset of original diameter edges. The label map need not be globally injective.

## Uniform asymptotic count and quantitative consequence

For a fixed full-rank lattice Gamma in the plane, the number of points of any translate in a disk of radius R is pi R^2/covol(Gamma)+O_Gamma(R^(2/3)), uniformly over translations. The same estimate holds for open disks. Here is the standard smoothing argument, included to specify the uniformity used: convolve the indicators of disks of radii R +/- h with a nonnegative smooth mass-one bump supported in a radius-h disk. These sandwich either the open or closed disk indicator (endpoint values cause no problem). Poisson summation on the lattice gives the constant term pi(R +/- h)^2/covol(Gamma). The nonzero dual frequencies have disk Fourier transform bounded by C R^(1/2)|xi|^(-3/2), from the Bessel J1 formula and its large-argument bound; the bump transform is O_N((1+h|xi|)^(-N)). Since the number of dual frequencies with norm in [T,2T] is O_Gamma(T^2), summation in dyadic shells is O_Gamma(R^(1/2) h^(-1/2)). Translation enters only as modulus-one factors. Set h=R^(-1/3); the area sandwich error and the nonzero sum are O_Gamma(R^(2/3)). Rotation of Gamma makes no change to any constant because the disk and bump can be radial. See Ben Green's Fourier-analysis notes on the Gauss circle problem for the standard disk argument (https://people.maths.ox.ac.uk/greenbj/papers/rkp.pdf, Theorem 9); the translated lattice version follows as above.

Subtract the open inner disk from the closed outer disk. Uniformly in 0<=r<1/2 and in lattice orientation,
  M(D,r) = 4*pi*D*r/c0 + O(D^(2/3)).
Combining with (1) gives
  #{e:d_e<=r} <= (2*pi/c0) r D + O(D^(2/3)).       (2)

Use the existing native original-core diameter-chord multiplicity theorem, recorded in worker STATE and run 47478956837: for every original triangle-free global optimizer there are k>=D distinct original diameter chords (take that core's chord set E, or all original chords). Put C=2*pi/c0. Then:
* At least k-D/2-O(D^(2/3)) chords have d_e>c0/(4*pi)=sqrt(3)/(8*pi). In particular at least D/2-o(D) chords have one endpoint farther than sqrt(3)/(16*pi) from L.
* The mean endpoint-error sum satisfies (1/k) sum_{e in E} d_e >= c0/(4*pi)-O(D^(-1/3)). Indeed integrate k-#{e:d_e<=r} from 0 to 1/C<1/2, using (2); the lower bound is k/C-D/(2C)-O(D^(2/3)), then divide by k>=D.
* No sequence of original triangle-free optimizers with unbounded D can have ALL original diameter terminals at distance <=epsilon from a common triangular lattice if epsilon<sqrt(3)/(8*pi), a fixed positive tolerance. For both endpoints good d_e<=2epsilon, and (2) contradicts k>=D eventually. This is stronger than exact lattice membership; it is uniform in phase and rotation.

These are weighted chord/terminal conclusions, not a linear lower bound on the number of distinct bad sites.

## Independent exceptional-terminal bound

Let 0<=epsilon<1/4 and B be the set of original diameter terminals at distance >epsilon from L; b=|B|. Good-good chords satisfy (2) with r=2epsilon. Fix a bad terminal x. Its good neighbors at diameter distance D have distinct nearest lattice labels (otherwise the original neighbors have mutual distance <=2epsilon<1). These labels lie in the annulus centered at x with radii D +/- epsilon. The uniform translated disk estimate above gives at most (4*pi/c0)epsilon D+O(D^(2/3)) such neighbors. Bad-bad chords are at most b(b-1)/2. Hence for every original triangle-free global optimizer,
  D <= (b+1)[(4*pi/c0)epsilon D+O(D^(2/3))]+b(b-1)/2.    (3)
The O constant is absolute for the fixed unit triangular lattice. In particular b+1 >= c/(epsilon+D^(-1/3)) for some absolute c>0 and all sufficiently large D: if b^2>=D then b>=sqrt(D), which already gives the result; otherwise subtract b^2/2<D/2 from (3) and divide. At epsilon=0 this requires Omega(D^(1/3)) exceptional original diameter terminals. For epsilon(D)->0 their number diverges. This argument avoids assuming any bounded diameter degree.

A version for a union of m translates of one rotated triangular lattice follows by replacing the vector annulus by the symmetric union of at most m^2 translates of the difference lattice, and the bad-good count by the sum over m translates; (1) remains injective into sign classes of the union. For fixed m the tolerance scales as 1/m^2. No claim for arbitrary differing orientations.

## Scope and next obligation

All results above are written mathematics. The count of original diameters is an earlier native theorem, not a new kernel replay. The annulus proof uses standard analytic lattice discrepancy (Poisson summation and Bessel decay); neither it nor the midpoint lemma has been Lean-checked here. No unrestricted root claim. The prior strict full-lattice Hall theorem only provides distance <1, not the roughly 0.069 uniform tolerance needed here. The current results quantify a boundary obstacle: even if nearly every interior point has a very accurate common lattice label, enough original diameter terminals must resist that accuracy. To resolve the root one must connect the positive-density original nonunit matching or true optimality to a much stronger control of these boundary errors, or construct a global competitor that uses the boundary obstruction. No inference from a new minimizer to the original universal statement.
