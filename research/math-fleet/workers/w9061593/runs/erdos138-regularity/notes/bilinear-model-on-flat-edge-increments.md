# Two physical anchors yield a bilinear model from globally affine edge increments

Consider the two-dimensional version of the true heavy-domain problem. Write F(x,z) for an actual separately Freiman-six output on a subset of F_p². Suppose the true set of marked horizontal edges (h,x,z), with endpoints (x,z),(x+h,z), has a subcollection of ambient density γ>0 such that each edge in that subcollection satisfies

  F(x+h,z)−F(x,z)=a_h z+b_h.

The slope and intercept may vary freely with h; the anchor argument does not assume any control of their variation. The empty eighth-moment cover in the previous note gives precisely such a subcollection whenever a positive fraction of side lengths meets its raw-marginal criterion (use the one-dimensional version of the same all-origin purification).

Average over x to choose a single a whose witnessed edges produce a set D of pairs (x',z) of density ≥γ, with x'=a+h. Write g(z)=F(a,z), defined on its actual anchor slice; on D, F(x',z)=g(z)+a_{x'−a}z+b_{x'−a}. For independent z₁,z₂, the expected density of D′={(x,z)∈D:(x,z₁),(x,z₂)∈D} is E_x (dens D_x)³≥γ³. Equal choices cost at most 1/p; if p≥2γ⁻³ some distinct z₁,z₂ retain density ≥γ³/2. Put T={x:(x,z₁),(x,z₂)∈D}. Define g₁(x)=F(x,z₁), g₂(x)=F(x,z₂) on T. Both are genuine order-six maps on the same physical inputs. Write λ₁(z)=(z₂−z)/(z₂−z₁), λ₂(z)=(z−z₁)/(z₂−z₁). Every retained point satisfies the exact identity

  F(x,z)=g(z)+λ₁(z)(g₁(x)−g(z₁))+λ₂(z)(g₂(x)−g(z₂)).

Apply the stock dyadic Freiman-Bohr extension once to the vector (g₁,g₂) on T and once to g on its physical slice, each of density ≥γ³/2. The union of these two sets of characters has rank polynomial in log(2/γ). Simultaneous Dirichlet approximation chooses a single physical step q so that every n q, |n|≤L, stays in both local-additivity neighborhoods. Consequently all three anchor maps agree with ordinary affine functions on their true intersections with every progression of this step. Averaging the two initial points independently gives a physical L×L box on which D′ retains density ≥γ³/2. The displayed formula is now a genuine biaffine polynomial on this box, agreeing at every member of that original retained set. The stock estimates allow L≥p^(1/polylog(2/γ)) once log p exceeds an appropriate polynomial in log(2/γ).

This gives a full qualitative and quantitative bilinear piece in the raw eighth-moment regular branch. Its interpolants are actual original row/column values. It also records why a priori modeling all freely varying coefficients a_h,b_h is unnecessary. For the unrestricted three-dimensional problem, transverse faces that fail the raw regularity condition still need a uniform solution or a mutually compatible selection of their local spectra.
