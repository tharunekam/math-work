import VectorPositiveOriginalPlanarStage
import OriginalPlanarPairRounding

open Finset E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- The vector-valued original planar extraction has density and list size
depending only on the original density. Floors for every actual
height-pair threshold are chosen inside the proof. -/
theorem rounded_vector_original_planar_stage {I : Type} {p out P W H B : ℕ}
    [Fact p.Prime] [Fact out.Prime] [Fact P.Prime]
    [Nonempty (Fin H)] (A : Finset (Fin 2 → ZMod p)) (ξ : (Fin 2 → ZMod p) → I → ZMod out)
    (base : Fin 2 → ZMod p) (q : ZMod p) (qn : q≠0) (oldDrift : 48*(q.val*W)≤p)
    (S : Finset (Fin W × Fin H)) (wp : 0<W) (hp : 0<H) (height : H≤out)
    (fits : W≤P) (wrap : 6*(W-1)<P) {δ : ℝ} (dp : 0<δ)
    (mass : δ*((W*H:ℕ):ℝ)≤S.card) (host : P≤24*W)
    (heightRoom : 16≤δ*(H:ℝ)) (areaRoom : 16≤δ*(W:ℝ)*H)
    (pairRoom : 8192≤δ^3*(W:ℝ)*H) (r C : ℕ) (rp : 1≤r)
    (cp : 0<C) (cap : (4*C)^2≤P) (cost : 192≤δ*C) (vfit : P≤C*H) (hfit : P≤C*W) :
    let η := δ^3/196608
    let N := ⌈8192/δ^3⌉₊
    let U := uniformFreimanRank η r
    let R := max 1 ((N:ℝ)*(U:ℝ))
    let ρ := min 1 (η/(8*max 1 (U:ℝ)))
    let parent := fun w : Fin W × Fin H =>
      (![base 0+q*(w.1.val:ZMod p),base 1+q*(w.2.val:ZMod p)] : Fin 2 → ZMod p)
    1≤η*(4:ℝ)^r →
    (∀ w ∈ S, parent w ∈ A) →
    (∀ y, IsAddFreimanHom 6 {x : ZMod p | (![x,y] : Fin 2 → ZMod p) ∈ A} Set.univ
      (fun x => ξ ![x,y])) →
    (∀ k : Fin W, ∃ a b : I → ZMod out, ∀ y, (k,y) ∈ S → ∀ i, ξ (parent (k,y)) i=a i+(y.val:ZMod out)*b i) →
    64*R*Real.log (64/ρ)≤Real.log (P:ℝ) →
    2*(B:ℝ)≤Real.exp (Real.log (P:ℝ)/(64*R)) →
    ∃ Γ : OriginalVectorPlanarChart p out B A ξ (δ/48), (Γ.J:ℝ)*δ^3≤8192 := by
  classical
  intro η N U R ρ parent power inside horiz rows space target
  let h := ⌊δ*(H:ℝ)/8⌋₊+1
  let T := ⌊δ*(W:ℝ)*H/8⌋₊
  let u := ⌊δ^3*(W:ℝ)*H/4096⌋₊
  obtain ⟨up,budget,loss,pairMass,bounded⟩ :=
    rounded_original_planar_pair_parameters dp wp hp host heightRoom areaRoom pairRoom
  let J := W*H/u
  have paid : J*u≤W*H := Nat.div_mul_le_self _ _
  have weight : (J:ℝ)*δ^3≤8192 := bounded J paid
  have jn : J≤N := by
    have h₁ : (J:ℝ)≤8192/δ^3 := (le_div_iff₀ (by positivity)).mpr weight
    exact_mod_cast h₁.trans (Nat.le_ceil _)
  have ep : 0<η := by dsimp only [η]; positivity
  obtain ⟨smaller,wider⟩ := original_planar_rank_envelope (r:=r) ep (Fact.out : P.Prime).pos jn
  obtain ⟨Γ,num⟩ := vector_positive_original_planar_stage A ξ base q qn oldDrift S
    height fits wrap h T u up budget dp ep pairMass mass host (by simpa only [Nat.cast_mul,mul_assoc] using loss)
    r C rp power cp cap cost vfit hfit inside horiz rows (smaller space) (target.trans wider)
  have nreal : (Γ.J:ℝ)≤J := by exact_mod_cast num
  exact ⟨Γ,(mul_le_mul_of_nonneg_right nreal (by positivity)).trans weight⟩

end E138Regularity.PhysicalProbeSampling
