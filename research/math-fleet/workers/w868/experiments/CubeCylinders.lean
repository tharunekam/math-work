import W868Draft.CubeFiniteProjection
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

namespace W868.CubeCoding
universe u v w
variable {V : Type u} {K : Type v}

/-- Signed finite coordinate tests; a conflicting test is allowed and simply
does not hold of any bit string. -/
abbrev Pixel (K : Type v) := Finset (K × Bool)

def cylinder (x : K → Bool) : Set (Pixel K) :=
  {p | ∀ t ∈ p, x t.1 = t.2}

theorem cylinder_separates (e : V ↪ (K → Bool)) : Separates (fun x => cylinder (e x)) := by
  classical
  intro S x hx
  let D := S.erase x
  have different (y : D) : ∃ i, e x i ≠ e y.val i := by
    by_contra! eq
    have same : x = y.val := e.injective (funext eq)
    exact (Finset.mem_erase.mp y.property).1 same.symm
  choose ix disagree using different
  let pixel : Pixel K := D.attach.image fun y => (ix y, e x (ix y))
  have good : pixel ∈ cylinder (e x) := by
    intro t ht
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ht
    rfl
  refine ⟨pixel, ?_⟩
  intro y hy
  constructor
  · intro holds
    by_contra ne
    have yd : y ∈ D := Finset.mem_erase.mpr ⟨Ne.symm ne, hy⟩
    let z : D := ⟨y,yd⟩
    have member : (ix z, e x (ix z)) ∈ pixel :=
      Finset.mem_image.mpr ⟨z, D.mem_attach z, rfl⟩
    exact disagree z (holds _ member).symm
  · rintro rfl
    exact good

theorem pixel_card (K : Type v) [Infinite K] : Cardinal.mk (Pixel K) = Cardinal.mk K := by
  calc
    _ = Cardinal.mk (K × Bool) := Cardinal.mk_finset_of_infinite _
    _ = Cardinal.mk K * 2 := by simp [Cardinal.mk_prod]
    _ = _ := Cardinal.mul_eq_left (Cardinal.aleph0_le_mk K)
      (Cardinal.ofNat_le_aleph0.trans (Cardinal.aleph0_le_mk K)) (by norm_num)

noncomputable def pixelEquiv (K : Type v) [Infinite K] : Pixel K ≃ K :=
  Classical.choice (Cardinal.eq.mp (pixel_card K))

noncomputable def compressedCode [Infinite K] (e : V ↪ (K → Bool)) (x : V) : Set K :=
  {k | (pixelEquiv K).symm k ∈ cylinder (e x)}

theorem compressed_separates [Infinite K] (e : V ↪ (K → Bool)) : Separates (compressedCode e) := by
  intro S x hx
  obtain ⟨p, hp⟩ := cylinder_separates e S x hx
  refine ⟨pixelEquiv K p, ?_⟩
  intro y hy
  change (pixelEquiv K).symm ((pixelEquiv K) p) ∈ cylinder (e y) ↔ x = y
  rw [Equiv.symm_apply_apply]
  exact hp y hy

/-- An injection into the binary cube is the only size requirement. On
that same entire cube there is a graph determined by coordinatewise order
types, containing an induced copy, with the exact same K4 and palette tests. -/
theorem full_cube_representation [Infinite K] (e : V ↪ (K → Bool)) (G : SimpleGraph V) :
    ∃ (H : SimpleGraph (Set K)) (b : V → Set K), Function.Injective b ∧
      (∀ A B X Y, Profile A B X Y → (H.Adj A B ↔ H.Adj X Y)) ∧
      (∀ x y, H.Adj (b x) (b y) ↔ G.Adj x y) ∧
      (H.CliqueFree 4 ↔ G.CliqueFree 4) ∧
      (∀ C : Type w, Token.Covered C H ↔ Token.Covered C G) := by
  let b := compressedCode e
  have sep : Separates b := compressed_separates e
  exact ⟨cube b G, b, code_injective sep, fun _ _ _ _ p => adj_congr b G p,
    code_adj_iff b sep G, cliqueFree_four b sep G, fun C => cover_iff C b sep G⟩

end W868.CubeCoding

#print axioms W868.CubeCoding.cylinder_separates
#print axioms W868.CubeCoding.pixel_card
#print axioms W868.CubeCoding.compressed_separates
#print axioms W868.CubeCoding.full_cube_representation

namespace W868.CubeCoding
universe v w

theorem fixed_cube_witness_iff (K : Type v) [Infinite K] (C : Type w) :
    (∃ G : SimpleGraph (Set K), G.CliqueFree 4 ∧ ¬ Token.Covered C G) ↔
    (∃ H : SimpleGraph (Set K),
      (∀ A B X Y, Profile A B X Y → (H.Adj A B ↔ H.Adj X Y)) ∧
      H.CliqueFree 4 ∧ ¬ Token.Covered C H) := by
  classical
  constructor
  · rintro ⟨G,free,bad⟩
    let e : Set K ↪ (K → Bool) := ⟨fun A i => decide (i ∈ A), by
      intro A B h
      ext i
      have hi : decide (i ∈ A) = decide (i ∈ B) := congrFun h i
      by_cases a : i ∈ A <;> by_cases b : i ∈ B <;> simp_all⟩
    obtain ⟨H, _, _, invariant, _, four, cover⟩ := full_cube_representation.{v,v,w} e G
    exact ⟨H, invariant, four.2 free, fun h => bad ((cover C).1 h)⟩
  · rintro ⟨H, _, free, bad⟩
    exact ⟨H,free,bad⟩

end W868.CubeCoding
#print axioms W868.CubeCoding.fixed_cube_witness_iff
