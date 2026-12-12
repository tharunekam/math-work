# Radial deficiency: exact deletion count and a macroscopic witness

2026-12-12, w57 generation-5 bounded handoff.
Companion to ROBUST-RING-COMPARISON.md, commit
39d0e9429622952bfb2ecb5b6599a7c5f2565d19.
Written mathematics, no Lean acceptance asserted.

Let S be a finite set of core sites, Lambda a full-rank translated
lattice, and eps>=0. Fix an origin. Write
F_S(r)=|S intersect closed B(0,r)|, and define F_Lambda similarly.
Define the radial deficiency

    q* = max(0, max_{r>=0} (F_S(r)-F_Lambda(r+eps))).

The maximum is attained at a radius of some S site or is zero:
between S radii F_S stays fixed and F_Lambda is nondecreasing.

**Exact theorem.** q* is the minimum number of S sites that must
be discarded before an injective radial label map
|lambda(p)|<=|p|+eps exists. No Euclidean closeness of labels
is required.

Necessity: among F_S(r) original sites, at most q deleted,
each of the others requires a distinct lattice label within
radius r+eps. Thus q>=F_S(r)-F_Lambda(r+eps) for all r.

Sufficiency: order all S sites by increasing radius (ties arbitrary)
and discard the first q*. For the i-th remaining site of radius r,
there were at least q*+i original sites within radius r. Hence
F_Lambda(r+eps)>=F_S(r)-q*>=i. Assign to it the i-th lattice
point in nondecreasing radial order (ties arbitrary). This defines
the required injection. The proof also works for a finite label pool.

## Application to the original near-ring optimizer

Use the parameters of ROBUST-RING-COMPARISON, and set S=A minus Z.
If A is an original optimizer of diameter D>400000, then for
every translated one-separated full-rank lattice,

    q* >= (gamma-13 eta-4 eps)D - 10 B - 4000 D^(2/3)-11,

where gamma=0.0073 is the cited disk-packing surplus.
Thus when eta,eps->0 and B=o(D), every lattice has a disk centered
at the chosen origin in which the original CORE exceeds its lattice
label capacity by at least (gamma-o(1))D. This is stronger than a
count of sites that are simply not members of the lattice: angular
relabeling and arbitrary inward moves are already allowed.

For a unit triangular lattice the witnessing disk is macroscopic.
Let c0=sqrt(3)/2 and rho=1/sqrt(3), the cell area and covering
radius. The Voronoi cells whose centers are within r+eps cover
the radius-(r-rho)_+ disk up to its boundary, giving

    F_Lambda(r+eps) >= pi (r-rho)_+^2/c0.

Oler's packing inequality applied to the radius-r disk gives

    F_S(r) <= pi r^2/c0 + pi r + 1

(the r=0 case follows from distinctness). For r>=rho, subtract the
bounds, discard the negative constant -pi rho^2/c0, and use
rho/c0=2/3. For r<rho use r^2<=rho r. In either case,

    F_S(r)-F_Lambda(r+eps) <= (7 pi/3) r + 1.

Thus when q*>0 there is a witnessing radius
r >= 3(q*-1)/(7 pi). In the near-ring asymptotic regime this is
at least (3 gamma/(7 pi)-o(1))D. The necessary excess cannot be
confined to disks of sublinear radius. Oler's inequality is a
classical external result; this proof does not independently
formalize it or the Jeong packing inputs.

## Scope

The radial deletion formula is purely combinatorial and does not
need optimizer assumptions. The macroscopic excess conclusion is
conditional on the robust shell hypotheses. The earlier <1 Hall
transport does not ensure small one-sided radial deficiency, and
neither the shell hypotheses nor the required contradiction are
known for unrestricted optimizers. No exact root proof or new
Lean verification is claimed.
