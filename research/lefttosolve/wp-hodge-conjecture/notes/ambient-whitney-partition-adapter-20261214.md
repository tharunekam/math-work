# Ambient Whitney partition adapter candidate

The previous Whitney construction requires globally smooth ambient barycentric coordinates subordinate to the relative vertex stars. The candidate `W863AmbientPartition.lean` implements the finite open-cover analytic part, independently of a triangulation.

For a closed subset X of a finite-dimensional real normed space and a finite ambient open cover U, specialize Mathlib's SmoothPartitionOfUnity to the self model with corners. Obtain smooth nonnegative rho_i with sum equal to one on X and topological support in U_i. In particular, outside U_i both rho_i and its full ambient derivative vanish; topological support, not merely pointwise zero, is crucial here.

For a chart g taking an open domain D into X, the sum of rho_i composed with g is locally the constant one. Differentiating the germ and applying the finite sum derivative rule yields the zero sum of pullback covectors. This is the tangent hyperplane condition in the Whitney contraction argument; it avoids taking derivatives of nonsmooth original barycentric coordinates. These two candidate declarations have no source sorries, but need the full strict native compile/axiom audit. No theorem credit yet.

The pinned Mathlib sources PartitionOfUnity, ContMDiff/NormedSpace, FDeriv/Const and FDeriv/Add were checked for the exact support, finite sum, smoothness conversion and derivative lemmas. The candidate is listed in the integration manifest; the existing unchanged scheme workflow is triggered by the source change. No checker relaxation.

Still needed: registered finite smooth triangulation/chain comparison, relative-to-ambient open-star lift, specialization of the adapter to the registered HSpace, Whitney determinant closedness, prism orientation and integration, and Hodge-specific geometry. This is not a proof of the root or H1.

Reconciliation: fresh canonical W390 exact blob agrees with central signed landing 51395; H2 canonical read returned HTTP 404. Actual H2 native stock log again gives accepted verdict for repaired blob 9831cb8d80bdf16b753c43f948796d0502a3d813. The five-path failed run and six-path successful run remain distinct. Site deconfliction not completed; no new filing. See research/lefttosolve/wp-hodge-conjecture/receipts/20261214-ambient-partition-source-audit.json.
