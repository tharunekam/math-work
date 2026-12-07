import DenseFieldMirror

namespace Erdos132.ReflectionPersistence
open Finset
open scoped ComplexConjugate Classical
open DenseFieldMirror

/-- Sites exchanged in pairs. Fixed points on the axis are excluded. -/
noncomputable def moved (B : Finset ℂ) (f : ℂ → ℂ) : Finset ℂ :=
  B.filter fun x => f x ∈ B ∧ f x ≠ x

noncomputable def anti (a b z : ℂ) : ℂ := a * conj z + b

private theorem affine_square (a b z : ℂ) :
    anti a b (anti a b z) = (a * conj a) * z + (a * conj b + b) := by
  simp [anti, map_add, map_mul] <;> ring

/-- An antiaffine map exchanging two distinct points squares to the identity. -/
theorem involutive_of_swap {a b x y : ℂ} (ne : x ≠ y)
    (xy : anti a b x = y) (yx : anti a b y = x) : Function.Involutive (anti a b) := by
  have hx : (a * conj a) * x + (a * conj b + b) = x := by
    rw [← affine_square, xy, yx]
  have hy : (a * conj a) * y + (a * conj b + b) = y := by
    rw [← affine_square, yx, xy]
  have zero : (a * conj a - 1) * (x - y) = 0 := by linear_combination hx - hy
  have one : a * conj a = 1 := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr ne))
  intro z
  rw [affine_square, one, one_mul]
  rw [one, one_mul] at hx
  linear_combination hx

/-- The two coefficients are recovered over the field of an exchanged pair
and its complex conjugates. -/
theorem coefficients {K : IntermediateField ℚ ℂ} {a b x y : ℂ} (ne : x ≠ y)
    (kx : x ∈ K) (ky : y ∈ K) (cx : conj x ∈ K) (cy : conj y ∈ K)
    (xy : anti a b x = y) (yx : anti a b y = x) : a ∈ K ∧ b ∈ K := by
  change a * conj x + b = y at xy
  change a * conj y + b = x at yx
  have dn : conj x - conj y ≠ 0 := sub_ne_zero.mpr (fun h => ne ((starRingEnd ℂ).injective h))
  have coeff : a = (y - x) / (conj x - conj y) := by
    apply (eq_div_iff dn).mpr
    linear_combination xy - yx
  have ka : a ∈ K := by
    rw [coeff]
    exact K.div_mem (K.sub_mem ky kx) (K.sub_mem cx cy)
  have offset : b = y - a * conj x := by linear_combination xy
  refine ⟨ka, ?_⟩
  rw [offset]
  exact K.sub_mem ky (K.mul_mem ka cx)

/-- Inserting a field-external site can create a first exchanged pair;
it cannot enlarge a nonempty family of exchanged pairs. -/
theorem insert_bound (K : IntermediateField ℚ ℂ) (B : Finset ℂ) (p a b : ℂ)
    (outside : p ∉ K) (bk : ∀ x ∈ B, x ∈ K) (ck : ∀ x ∈ B, conj x ∈ K)
    (inv : Function.Involutive (anti a b)) :
    (moved (insert p B) (anti a b)).card ≤ max 2 (moved B (anti a b)).card := by
  classical
  let f := anti a b
  change (moved (insert p B) f).card ≤ max 2 (moved B f).card
  by_cases hit : (moved B f).Nonempty
  · obtain ⟨x, hx⟩ := hit
    obtain ⟨xb, yb, ne⟩ := mem_filter.mp hx
    obtain ⟨ka, kb⟩ := coefficients ne.symm (bk x xb) (bk _ yb)
      (ck x xb) (ck _ yb) (show anti a b x = f x from rfl) (inv x)
    have known (z : ℂ) (hz : z ∈ B) : f z ∈ K := K.add_mem (K.mul_mem ka (ck z hz)) kb
    have sub : moved (insert p B) f ⊆ moved B f := by
      intro z hz
      obtain ⟨zi, fi, nf⟩ := mem_filter.mp hz
      rcases mem_insert.mp zi with zp | zb
      · subst z
        rcases mem_insert.mp fi with fp | fb
        · exact (nf fp).elim
        · exact (outside ((inv p) ▸ known (f p) fb)).elim
      · refine mem_filter.mpr ⟨zb, ?_, nf⟩
        rcases mem_insert.mp fi with fp | fb
        · exact (outside (fp ▸ known z zb)).elim
        · exact fb
    exact (card_le_card sub).trans (le_max_right _ _)
  · have sub : moved (insert p B) f ⊆ {p, f p} := by
      intro z hz
      obtain ⟨zi, fi, nf⟩ := mem_filter.mp hz
      rcases mem_insert.mp zi with zp | zb
      · simp [zp]
      · rcases mem_insert.mp fi with fp | fb
        · have eq : z = f p := (inv z).symm.trans (congrArg f fp)
          simp [eq]
        · exact (hit ⟨z, mem_filter.mpr ⟨zb, fb, nf⟩⟩).elim
    exact ((card_le_card sub).trans card_le_two).trans (le_max_left _ _)

/-- Every reflection bisecting a realized pair is an antiaffine involution. -/
theorem explicit (x y : ℂ) (ne : x ≠ y) :
    ∃ a b : ℂ, (∀ z, reflectPair x y z = anti a b z) ∧ Function.Involutive (anti a b) := by
  let q := (y-x)/(conj y-conj x)
  let a := -q
  let b := y + q * conj x
  have rep (z : ℂ) : reflectPair x y z = anti a b z := by
    dsimp [a,b,q,reflectPair,anti]
    ring
  have dn : conj y - conj x ≠ 0 := sub_ne_zero.mpr (fun h => ne.symm ((starRingEnd ℂ).injective h))
  have xy : reflectPair x y x = y := by simp [reflectPair]
  have yx : reflectPair x y y = x := by
    unfold reflectPair
    rw [div_mul_cancel₀ _ dn]
    ring
  exact ⟨a,b,rep,involutive_of_swap ne ((rep x).symm.trans xy) ((rep y).symm.trans yx)⟩

/-- Uniform persistence up a chain of arbitrary intermediate fields. -/
theorem tower (U : ℕ → Finset ℂ) (K : ℕ → IntermediateField ℚ ℂ) (p : ℕ → ℂ)
    (s L : ℕ) (two : 2 ≤ L) (base : ∀ a b, Function.Involutive (anti a b) →
      (moved (U 0) (anti a b)).card ≤ L)
    (step : ∀ j < s, U (j+1) = insert (p j) (U j))
    (outside : ∀ j < s, p j ∉ K j) (bk : ∀ j < s, ∀ x ∈ U j, x ∈ K j)
    (ck : ∀ j < s, ∀ x ∈ U j, conj x ∈ K j) :
    ∀ j ≤ s, ∀ a b, Function.Involutive (anti a b) → (moved (U j) (anti a b)).card ≤ L := by
  intro j
  induction j with
  | zero => exact fun _ => base
  | succ j ih =>
    intro js a b inv
    have lt : j < s := by omega
    rw [step j lt]
    exact (insert_bound (K j) (U j) (p j) a b (outside j lt) (bk j lt) (ck j lt) inv).trans
      (max_le two (ih (by omega) a b inv))

theorem reflected_le {U : Finset ℂ} {L : ℕ}
    (cap : ∀ a b, Function.Involutive (anti a b) → (moved U (anti a b)).card ≤ L)
    {x y : ℂ} (ne : x ≠ y) : (reflected U x y).card ≤ L := by
  obtain ⟨a,b,rep,inv⟩ := explicit x y ne
  have maps : reflectPair x y = anti a b := funext rep
  simpa only [reflected, moved, maps] using cap a b inv

end Erdos132.ReflectionPersistence
#print axioms Erdos132.ReflectionPersistence.involutive_of_swap
#print axioms Erdos132.ReflectionPersistence.coefficients
#print axioms Erdos132.ReflectionPersistence.insert_bound
#print axioms Erdos132.ReflectionPersistence.explicit
#print axioms Erdos132.ReflectionPersistence.tower
#print axioms Erdos132.ReflectionPersistence.reflected_le
