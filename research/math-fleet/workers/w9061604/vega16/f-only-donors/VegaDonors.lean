import W160Mask
import SupportLift

/-! Conditional transfer for both 14-vertex F-only donors.
The fiber-mass proof follows W160's TenSupportHom.lean. The finite maps are
from maps.json, in the original registered Vega16 labeling. -/
namespace W9061604VegaDonors

open W160VegaRounding
open scoped BigOperators

abbrev X := Fin 14

private def label : V → Nat
  | .inl i => i.val
  | .inr i => 8 + i.val

private def fromLabel (n : Nat) : V :=
  if h : n < 8 then .inl ⟨n, h⟩
  else .inr ⟨(n - 8) % 8, Nat.mod_lt _ (by decide)⟩

/-- The last label denotes 13 in the first donor and 14 in the second. -/
def vertex (second : Bool) (i : X) : V :=
  fromLabel (if second && decide (i.val = 13) then 14 else i.val)

def donorRel (second : Bool) (i j : X) : Prop := adj (vertex second i) (vertex second j)

instance (second : Bool) : DecidableRel (donorRel second) :=
  fun i j => inferInstanceAs (Decidable (adj (vertex second i) (vertex second j)))

private def masks : Array Nat := #[16383, 57343, 61439, 63487, 64511, 65023, 65279, 65399, 65467, 65486, 65500, 65511, 65529]

private def donors : Array Bool := #[false, true, true, true, true, true, true, false, false, false, false, false, false]

private def images : Array (Array Nat) := #[
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 0],
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 13, 10],
  #[3, 4, 5, 6, 7, 9, 1, 2, 9, 10, 11, 12, 0, 8, 10, 13],
  #[9, 7, 6, 5, 4, 3, 2, 1, 10, 9, 8, 0, 12, 11, 13, 10],
  #[5, 4, 3, 2, 1, 0, 7, 6, 9, 8, 0, 12, 11, 10, 10, 13],
  #[3, 4, 5, 6, 7, 9, 1, 2, 12, 0, 8, 9, 10, 11, 13, 10],
  #[9, 7, 6, 5, 4, 3, 2, 1, 0, 12, 11, 10, 9, 8, 10, 13],
  #[4, 4, 4, 0, 9, 9, 12, 0, 1, 8, 13, 7, 10, 11, 6, 2],
  #[9, 9, 0, 4, 4, 4, 0, 12, 8, 1, 11, 10, 7, 13, 2, 6],
  #[0, 11, 11, 8, 0, 0, 1, 1, 10, 9, 4, 12, 13, 6, 7, 3],
  #[0, 0, 11, 8, 8, 0, 1, 1, 10, 9, 4, 12, 13, 6, 7, 3],
  #[4, 4, 4, 0, 0, 9, 12, 12, 1, 8, 13, 7, 10, 11, 6, 2],
  #[9, 0, 0, 4, 4, 4, 12, 12, 8, 1, 11, 10, 7, 13, 2, 6]
]

def active (k : Fin 13) (v : V) : Bool :=
  (masks[k.val]!).testBit (label v)

def secondDonor (k : Fin 13) : Bool := donors[k.val]!

def image (k : Fin 13) (v : V) : X :=
  ⟨((images[k.val]!)[label v]!) % 14, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem preserves_edges : ∀ (k : Fin 13) (i j : V),
    active k i = true → active k j = true → adj i j →
    donorRel (secondDonor k) (image k i) (image k j) := by decide +kernel

def DonorSparse (second : Bool) : Prop :=
  ∀ w : X → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
    (∀ a : X → Bool,
      (∀ i j, a i = true → a j = true → ¬(donorRel second) i j) →
      (∑ i, if a i then w i else 0) ≤ 2/5) →
    ∃ t : X → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧ (∑ i, t i) = 1/2 ∧
      W160Interpolation.edge (donorRel second) t t ≤ 1/25

theorem mask_of_support_hom (second : Bool) (target : DonorSparse second) (f : V → X) (w : V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬adj x y) → (∑ x ∈ I, w x) < 2/5)
    (hom : ∀ i j, adj i j → 0 < w i → 0 < w j → (donorRel second) (f i) (f j)) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧ (∑ i ∈ I, w i) ≤ 1/2 ∧
      1/2 - (∑ i ∈ I, w i) ≤ w j ∧ 25 * energy (choose w I j) ≤ 1 := by
  classical
  have hn' : (∑ j, W160SupportLift.push f w j) = 1 := by
    have h := W160SupportLift.regroup f w (fun _ => 1)
    simpa only [mul_one, hn] using h.symm
  have hw' (j : X) : 0 ≤ W160SupportLift.push f w j := by
    unfold W160SupportLift.push
    apply Finset.sum_nonneg
    intro i hi
    split
    · exact hw i
    · exact le_rfl
  have independent_mass (a : X → Bool)
      (ha : ∀ i j, a i = true → a j = true → ¬(donorRel second) i j) :
      (∑ j, if a j then W160SupportLift.push f w j else 0) ≤ 2/5 := by
    let I := Finset.univ.filter fun i => 0 < w i ∧ a (f i) = true
    have hi : ∀ x ∈ I, ∀ y ∈ I, ¬adj x y := by
      intro x hx y hy hadj
      obtain ⟨hxw, hxA⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨hyw, hyA⟩ := (Finset.mem_filter.mp hy).2
      exact ha (f x) (f y) hxA hyA (hom x y hadj hxw hyw)
    let b : X → ℝ := fun j => if a j then 1 else 0
    have eqm : (∑ i ∈ I, w i) = ∑ j, if a j then W160SupportLift.push f w j else 0 := by
      calc
        _ = ∑ i, w i * b (f i) := by
          change (∑ i ∈ Finset.univ.filter _, w i) = _
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro i _
          by_cases hp : 0 < w i
          · cases hb : a (f i) <;> simp [hp, hb, b]
          · have hz : w i = 0 := le_antisymm (le_of_not_gt hp) (hw i)
            simp [hz]
        _ = ∑ j, W160SupportLift.push f w j * b j := W160SupportLift.regroup f w b
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j _
          cases ha' : a j <;> simp [b, ha']
    rw [← eqm]
    exact (hind I hi).le
  obtain ⟨t, ht, hm, he⟩ := target _ hw' hn' independent_mass
  let R : V → V → Prop := fun i j => adj i j ∧ 0 < w i ∧ 0 < w j
  have hR : ∀ i j, R i j → (donorRel second) (f i) (f j) := by
    intro i j hij
    exact hom i j hij.1 hij.2.1 hij.2.2
  obtain ⟨u, hu, hmu, heu⟩ :=
    W160SupportLift.lift_half f R (donorRel second) hR w hw t ht hm he
  have same : energy u = W160Interpolation.edge R u u := by
    unfold energy W160Interpolation.edge
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : 0 < w i
    · by_cases hj : 0 < w j
      · simp [R, hi, hj]
      · have zero : u j = 0 := le_antisymm ((hu j).2.trans (le_of_not_gt hj)) (hu j).1
        simp [zero]
    · have zero : u i = 0 := le_antisymm ((hu i).2.trans (le_of_not_gt hi)) (hu i).1
      simp [zero]
  exact mask_of_half w u hu hmu (by rw [same]; linarith only [heu])


theorem mask_of_table (h : ∀ b : Bool, DonorSparse b) (k : Fin 13) (w : V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ x ∈ I, w x) < 2/5)
    (support : ∀ i, 0 < w i → active k i = true) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧ (∑ i ∈ I, w i) ≤ 1/2 ∧
      1/2 - (∑ i ∈ I, w i) ≤ w j ∧ 25 * energy (choose w I j) ≤ 1 :=
  mask_of_support_hom (secondDonor k) (h _) (image k) w hw hn hind
    (fun i j edge hi hj => preserves_edges k i j (support i hi) (support j hj) edge)

#print axioms preserves_edges
#print axioms mask_of_table

end W9061604VegaDonors
