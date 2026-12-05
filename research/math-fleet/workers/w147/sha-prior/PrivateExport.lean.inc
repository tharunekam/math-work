
/- W147 research export, appended after the complete credited proof of upstream PR #171492.
The three arguments to finite_shaMultiple_p are the exact arguments already used by the author
in OMA_B6_Core.finite_sha_prime. The original registered theorem specializes this result to p=3. -/
namespace OMA_B6_Core.W147Export

open scoped Classical
open WeierstrassCurve
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture BSDResearch

noncomputable section

abbrev RawSha (K : Type) [Field K] [NumberField K] (E : Affine K) := sha E

def rawZero {K : Type} [Field K] [NumberField K] (E : Affine K) : RawSha K E := shaZero E

def rawScale {K : Type} [Field K] [NumberField K] (E : Affine K) (p : ℕ) :
    RawSha K E → RawSha K E := shaMultiple p

theorem primeKernel (K : Type) [Field K] [NumberField K] (E : Affine K) [E.IsElliptic]
    (p : ℕ) (hp : p.Prime) : Finite {a : RawSha K E // rawScale E p a = rawZero E} :=
  finite_shaMultiple_p E p hp (OMA_B6_H1.target_H1 K E p hp).1 (OMA_B6_H1.target_H1 K E p hp).2
    (fun v A hA h1 h2 h3 h4 h6 hΔ hvp F hF Q s hs hsF hpt hfix ↦
      OMA.LocalNeronOggShafarevich.target_H2 E p hp v A hA h1 h2 h3 h4 h6 hΔ hvp F hF Q s hs hsF
        hpt hfix)

end
end OMA_B6_Core.W147Export

#print axioms OMA_B6_Core.W147Export.primeKernel
