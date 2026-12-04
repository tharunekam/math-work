# Bipartite CM windows: a sharp volume obstruction and its limits

Worker: w32 / pr_audit.
Date: 2026-12-04.
Status: ordinary mathematical deductions. The main volume inequality and its normalization were independently checked by claim_audit. No Lean, novelty, or Erdos661 root-solution claim.

## 1. Primary-source context

Will Sawin's section 7 of Alon et al., “Remarks on the disproof of the unit distance conjecture,” arXiv:2605.20695v1 (20 May 2026), pp.13–14, discusses a distinct-distance construction from CM fields:
https://arxiv.org/pdf/2605.20695v1

It compares the volume/discriminant cost of bounding all conjugate norm values with savings from inert-prime valuation restrictions. Its proposed Golod–Shafarevich route pays a ramification cost larger than the stated sieve gain. These are construction obstacles, not an impossibility theorem for all high-degree point sets.

The question here is narrower: can choosing different windows for the two color classes, including anisotropic or correlated windows, improve the geometric part of that comparison?

## 2. Exact norm-image volume inequality

Let d>=1 and identify C^d with R^(2d), with ordinary Lebesgue measure in real and imaginary coordinates. Define
  Phi(z_1,...,z_d)=(|z_1|^2,...,|z_d|^2).
For arbitrary compact U,V subset C^d, put S=Phi(U-V). Then
  vol_d(S) >= (4/pi)^d sqrt(vol_(2d)(U) vol_(2d)(V)).      (1)

This applies to separate windows, different volumes, anisotropy, disconnected windows, and correlations between the embeddings.

Proof. The multiplicative Brunn–Minkowski inequality, or Prekopa–Leindler applied to indicator functions, gives
  vol_(2d)((U-V)/2) >= sqrt(vol_(2d)(U) vol_(2d)(V)).
Scaling in real dimension 2d therefore gives
  vol_(2d)(U-V) >= 4^d sqrt(vol_(2d)(U) vol_(2d)(V)).       (2)

For any compact S subset [0,infinity)^d, polar coordinates in each complex factor give
  vol_(2d)(Phi^(-1)(S)) = pi^d vol_d(S).                 (3)
Indeed, with s_j=r_j^2, the factor r_j dr_j dtheta_j integrates to pi ds_j. Since U-V is contained in Phi^(-1)(Phi(U-V)), combining (2) and (3) proves (1).

The constant is sharp. If U=V is a centered product of complex disks of radii R_j, then
  vol(U)=pi^d product_j R_j^2,
  Phi(U-V)=product_j [0,4R_j^2],
so equality holds. More generally, equal centered convex windows invariant under independent coordinate rotations also attain equality.

A rectangular box used to contain S has at least vol_d(S), so replacing the exact norm image with coordinatewise min/max intervals cannot improve this bound.

The standard Prekopa–Leindler statement used here is Theorem 1 in Gozlan–Roberto–Samson–Tetali, “Transport proofs of some discrete variants of the Prekopa–Leindler inequality,” p.1:
https://tetali.math.gatech.edu/PUBLIS/PL-Transp-GRST.pdf

## 3. Exact discriminant normalization

Let K be a CM field of degree 2d, with totally real subfield F of degree d. Use one embedding from each conjugate pair to place O_K in C^d, and the d real embeddings to place O_F in R^d.

With the ordinary Lebesgue measures just specified,
  covol(O_K)=2^(-d) sqrt(|Delta_K|),
  covol(O_F)=sqrt(Delta_F).

The first factor follows directly from the discriminant matrix: replacing the two complex rows sigma and conjugate(sigma) by Re(sigma), Im(sigma) changes absolute determinant by a factor of two for each pair. Thus the factor 2^(-d) must be retained in exact constants.

In a legitimate fixed-field homothetic lattice-counting regime, take
  A_T=O_K intersect T U,  B_T=O_K intersect T V.
Assume U,V and S=Phi(U-V) have the boundary regularity needed for ordinary lattice asymptotics. Then
  |A_T| ~ T^(2d) vol(U)/covol(O_K),
  |B_T| ~ T^(2d) vol(V)/covol(O_K).
An unsieved norm-value envelope is O_F intersect T^2 S, whose size is asymptotic to
  T^(2d) vol(S)/covol(O_F).

Its size divided by sqrt(|A_T||B_T|) has limiting value at least
  (2/pi)^d sqrt(|Delta_K|/Delta_F).                     (4)

This is the exact standard-discriminant normalization of the geometric comparison. The roughly stated point count in Sawin's discussion omits the exponential factor 2^d arising from the complex embedding covolume. For a normalization check, K=Q(i), F=Q gives (2/pi)*sqrt(4)=4/pi, the actual ratio of the interval [0,4R^2] to the number of Gaussian integers in a radius-R disk.

The correction does not remove the qualitative ramification-versus-sieve obstruction discussed there. It does matter when comparing explicit exponential constants.

## 4. Different fractional ideals do not lower this envelope cost

The same calculation allows different nonzero fractional ideals I,J of O_K. Put L=I+J. Then differences of points of I and J lie in L, and their relative norms lie in the fractional ideal N_(K/F)(L) of F.

The point covolumes are N(I)covol(O_K) and N(J)covol(O_K). The norm-value ideal has covolume N(L)covol(O_F), because the absolute norm of N_(K/F)(L) equals the absolute norm of L.

Consequently the geometric envelope ratio acquires the additional factor
  sqrt(N(I)N(J))/N(I+J)
    =sqrt([I+J:I][I+J:J]) >=1.                         (5)

One may see the containment of norms locally: for every prime of F, the valuation of the norm of an element of L is at least the ideal-norm valuation of L. The identity of absolute norms is the usual local residue-degree formula.

Thus using two different ideal lattices, before exploiting additional coset or sieve restrictions, is no better than using one common ideal. This remains an envelope statement. Tracking a particular translated ideal coset can impose extra congruence restrictions that the ideal norm alone does not record.

## 5. A separate bound on actual distances for norm-shell constructions

The large norm-one sets used as directions in a unit-distance construction cannot directly serve as one color class of a balanced few-distance construction.

More generally, suppose A lies on r circles and B contains a point b different from all their centers. Each circle centered at b meets each support circle in at most two points, so
  D(A,B) >= |A|/(2r).                                  (6)
The required b exists whenever |B| exceeds the number of distinct support centers, in particular whenever |B|>r.

For norm shells centered at the origin, any B with at least two points supplies such a b. In particular, if A itself is a norm-one set and |B|>=2, then D(A,B)>=|A|/2.

For balanced n-point classes satisfying the requested little-o bound, a representation of one class by r_n circles must therefore have r_n/sqrt(log n) tending to infinity. This is an actual finite-distance constraint; it does not use a counting envelope.

## 6. What remains open after these calculations

1. Inequality (1) prevents a gain from choosing separate, anisotropic, or correlated full-dimensional CM windows within the volume comparison. It holds independently of the degree and field.

2. Equations (4) and (5) concern an upper envelope for possible norm values. A lower bound on that envelope is not a lower bound on the actual finite cross-distance set.

3. The lattice asymptotics invoked for (4) are justified for a fixed field and sufficiently regular expanding windows. They supply no uniform error estimate when the degree, discriminant, or shape changes with T.

4. Sparse subsets, windows exploiting exceptional discrete point concentrations, and correlations between arithmetic restrictions and geometry remain outside this obstruction. Zero-volume slices also require a different analysis; (1) is then trivial.

5. The inert-prime sieve savings must still be established with the required arithmetic uniformity and compared against the exact field cost. The calculation does not assert that all possible field families fail.

These points prevent the unit-distance result from being converted into a few-distance construction by either a counting inversion or a change of window shapes alone.
