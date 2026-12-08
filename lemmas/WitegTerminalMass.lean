import WitegTerminalCoverage
import WitegDonorFilter
import WitegTerminalCap
import WitegSmoothTail
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Relating terminal costs to the finite strips of the omitted geometric sum. -/
namespace WitegTerminalMass

open WitegTerminalCoverage
open WitegSmoothTail

def weight (r s : ℚ) (x : Exponents) : ℚ :=
  2 * (1/2 : ℚ)^x.1 * r^x.2.1 * s^x.2.2

theorem cost_eq_weight {w z p : ℕ} (hw : 2 < w) (hz : w < z) (h : terminal w z p) :
    WitegTerminalCap.cost p = weight (1/(w:ℚ)) (1/(z:ℚ)) (exponents w z p) := by
  let x := exponents w z p
  have hnat : p+1 = 2^x.1 * w^x.2.1 * z^x.2.2 := reconstruct hw hz h
  have hrat : (p:ℚ)+1 = (2:ℚ)^x.1 * (w:ℚ)^x.2.1 * (z:ℚ)^x.2.2 := by
    exact_mod_cast hnat
  change 2 / ((p:ℚ)+1) = 2*(1/2:ℚ)^x.1*(1/(w:ℚ))^x.2.1*(1/(z:ℚ))^x.2.2
  rw [hrat]
  simp [div_eq_mul_inv, mul_inv_rev, inv_pow, mul_assoc, mul_comm, mul_left_comm]

private def addCoord (o x : Exponents) : Exponents :=
  (o.1+x.1, o.2.1+x.2.1, o.2.2+x.2.2)

private def box (o : Exponents) (a b c : ℕ) : Finset Exponents :=
  (((Finset.range a).product ((Finset.range b).product (Finset.range c))).image (addCoord o))

private theorem mem_box {x o : Exponents} {a b c : ℕ}
    (hk : o.1 ≤ x.1 ∧ x.1 < o.1+a)
    (hi : o.2.1 ≤ x.2.1 ∧ x.2.1 < o.2.1+b)
    (hj : o.2.2 ≤ x.2.2 ∧ x.2.2 < o.2.2+c) : x ∈ box o a b c := by
  refine Finset.mem_image.mpr ⟨(x.1-o.1,x.2.1-o.2.1,x.2.2-o.2.2), ?_, ?_⟩
  · apply Finset.mem_product.mpr
    refine ⟨Finset.mem_range.mpr (by dsimp; omega), Finset.mem_product.mpr ?_⟩
    exact ⟨Finset.mem_range.mpr (by dsimp; omega), Finset.mem_range.mpr (by dsimp; omega)⟩
  · apply Prod.ext
    · dsimp [addCoord]; omega
    · apply Prod.ext <;> dsimp [addCoord] <;> omega

private theorem geom_sum (r : ℚ) (n : ℕ) :
    ∑ i ∈ Finset.range n, r^i = geom r n := by
  induction n with
  | zero => simp [geom]
  | succ n ih => rw [Finset.sum_range_succ, ih, geom]

private theorem weight_box (r s : ℚ) (o : Exponents) (a b c : ℕ) :
    ∑ x ∈ box o a b c, weight r s x =
    weight r s o * geom (1/2) a * geom r b * geom s c := by
  classical
  unfold box
  rw [Finset.sum_image]
  · have term (k i j : ℕ) : weight r s (addCoord o (k,i,j)) =
        ((weight r s o * (1/2:ℚ)^k) * r^i) * s^j := by
      simp only [weight, addCoord, pow_add]
      ring
    simp only [Finset.sum_product, term, ← Finset.mul_sum, ← Finset.sum_mul, geom_sum]
  · intro x _ y _ hxy
    have hk := congrArg Prod.fst hxy
    have hi := congrArg (fun v : Exponents => v.2.1) hxy
    have hj := congrArg (fun v : Exponents => v.2.2) hxy
    dsimp [addCoord] at hk hi hj
    exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

private theorem union_sum_le (A B : Finset Exponents) (f : Exponents → ℚ)
    (positive : ∀ x, 0 ≤ f x) :
    ∑ x ∈ A ∪ B, f x ≤ (∑ x ∈ A, f x) + ∑ x ∈ B, f x := by
  classical
  have heq := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have hnon : 0 ≤ ∑ x ∈ A ∩ B, f x := Finset.sum_nonneg fun x _ => positive x
  linarith

/-- The terminal budget before parity corrections. -/
def budget (K I : ℕ) (r s : ℚ) : ℚ :=
  2*(1/(1-r))*(s/(1-s)) + 2*(1/(1-r)-geom r (I+1)) + 2*(1/2 : ℚ)^K*geom r (I+1)

private theorem weight_nonneg {r s : ℚ} (hr : 0 ≤ r) (hs : 0 ≤ s) (x : Exponents) :
    0 ≤ weight r s x :=
  mul_nonneg (mul_nonneg (mul_nonneg (by decide) (pow_nonneg (by decide) _))
    (pow_nonneg hr _)) (pow_nonneg hs _)

/-- A finite collection of distinct omitted coordinates fits in three boxes.
The geometric budget bounds any such collection, including a collection
enlarged by coordinates known to be impossible for an actual prime donor. -/
theorem coordinate_budget {r s : ℚ} (r0 : 0 ≤ r) (r1 : r < 1)
    (s0 : 0 ≤ s) (s1 : s < 1) {K I : ℕ} (X : Finset Exponents)
    (positive : ∀ x ∈ X, 0 < x.1) (hidden : ∀ x ∈ X, omitted K I x) :
    ∑ x ∈ X, weight r s x ≤ budget K I r s := by
  let m := X.sup (fun x : Exponents => max x.1 (max x.2.1 x.2.2)) + 1
  let a := box (1,0,1) m m m
  let b := box (1,I+1,0) m m 1
  let c := box (K+1,0,0) m (I+1) 1
  have covered : X ⊆ a ∪ b ∪ c := by
    intro x hx
    have bound := Finset.le_sup (f := fun x : Exponents => max x.1 (max x.2.1 x.2.2)) hx
    have hk := positive x hx
    rcases hidden x hx with hj | ⟨hj,hi⟩ | ⟨hj,hi,hk'⟩
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      apply mem_box <;> dsimp [m] <;> omega
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      apply mem_box <;> dsimp [m] <;> omega
    · apply Finset.mem_union_right
      apply mem_box <;> dsimp [m] <;> omega
  have pos := weight_nonneg r0 s0
  calc
    _ ≤ ∑ x ∈ a ∪ b ∪ c, weight r s x :=
      Finset.sum_le_sum_of_subset_of_nonneg covered (fun x _ _ => pos x)
    _ ≤ _ := (union_sum_le (a ∪ b) c (weight r s) pos).trans
      (add_le_add_right (union_sum_le a b (weight r s) pos) _)
    _ = geom (1/2) m * geom r m * (s * geom s m)
        + geom (1/2) m * (r^(I+1) * geom r m)
        + ((1/2:ℚ)^K * geom (1/2) m) * geom r (I+1) := by
      simp only [a,b,c,weight_box,weight, pow_succ, pow_zero, pow_one, geom, mul_zero,
        zero_add, mul_one, one_mul]
      ring
    _ ≤ _ := omitted_boxes_le r0 r1 s0 s1 I K m m m m m m

private theorem actual_le_coordinate_sum {w z Z : ℕ} (hw : 2 < w) (hz : w < z)
    (hZ : 1 < Z) (hZz : Z ≤ z) (donors : Finset ℕ)
    (supported : ∀ p ∈ donors, terminal w z p) :
    ∑ p ∈ donors, WitegTerminalCap.cost p ≤
      ∑ x ∈ donors.image (exponents w z), weight (1/(w:ℚ)) (1/(Z:ℚ)) x := by
  let e := exponents w z
  let r := 1/(w:ℚ)
  let s := 1/(Z:ℚ)
  have wh : (1:ℚ) < w := by exact_mod_cast (show 1 < w by omega)
  have Zh : (1:ℚ) < Z := by exact_mod_cast hZ
  obtain ⟨t0, hts, _⟩ := reciprocal_rate Zh (by exact_mod_cast hZz : (Z:ℚ) ≤ z)
  have r0 := (reciprocal_rate wh (le_refl (w:ℚ))).1
  calc
    _ ≤ ∑ p ∈ donors, weight r s (e p) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [cost_eq_weight hw hz (supported p hp)]
      apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t0 hts _) _
      exact mul_nonneg (mul_nonneg (by decide) (pow_nonneg (by decide) _)) (pow_nonneg r0 _)
    _ ≤ _ := sum_le_index_cover hw hz donors (donors.image e) supported
      (fun p hp => Finset.mem_image_of_mem e hp) (weight r s)
      (fun x _ => weight_nonneg r0 (t0.trans hts) x)

/-- The unrefined bound on all actual omitted terminal costs. -/
theorem omitted_mass_le {w z Z K I : ℕ} (hw : 2 < w) (hz : w < z)
    (hZ : 1 < Z) (hZz : Z ≤ z) (donors : Finset ℕ)
    (supported : ∀ p ∈ donors, terminal w z p)
    (evenSucc : ∀ p ∈ donors, 2 ∣ p+1)
    (hidden : ∀ p ∈ donors, omitted K I (exponents w z p)) :
    ∑ p ∈ donors, WitegTerminalCap.cost p ≤ budget K I (1/(w:ℚ)) (1/(Z:ℚ)) := by
  apply (actual_le_coordinate_sum hw hz hZ hZz donors supported).trans
  have wr := reciprocal_rate (by exact_mod_cast (show 1 < w by omega) : (1:ℚ) < w) (le_refl _)
  have Zr := reciprocal_rate (by exact_mod_cast hZ : (1:ℚ) < Z) (le_refl _)
  apply coordinate_budget wr.1 wr.2.2 Zr.1 Zr.2.2
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact positive_binary_index (w:=w) (z:=z) (evenSucc p hp)
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact hidden p hp

/-- The six forbidden exponents in the alternate finite search. -/
def holes : Finset Exponents := {(1,0,1),(3,0,1),(5,0,1),(7,0,1),(9,0,1),(11,0,1)}

private theorem hole_facts {x : Exponents} (h : x ∈ holes) :
    0 < x.1 ∧ x.1 % 2 = 1 ∧ x.2.1 = 0 ∧ x.2.2 = 1 := by
  simp only [holes, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem holes_weight (r s : ℚ) :
    ∑ x ∈ holes, weight r s x = (1365/1024:ℚ)*s := by
  norm_num [holes, weight, Finset.sum_insert] <;> ring

private theorem holes_disjoint {w z : ℕ} (hw : 2 < w) (hz : w < z) (residue : z%3=2)
    (donors : Finset ℕ) (supported : ∀ p ∈ donors, terminal w z p)
    (primes : ∀ p ∈ donors, p.Prime) (large : ∀ p ∈ donors, 3 < p) :
    Disjoint (donors.image (exponents w z)) holes := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx hhole
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨_,odd,hi,hj⟩ := hole_facts hhole
  have h := reconstruct hw hz (supported p hp)
  simp only [value, hi, hj, pow_zero, pow_one, mul_one] at h
  have even := WitegDonorFilter.terminal_even_exponent (large p hp)
    (fun d hd => (Nat.dvd_prime (primes p hp)).mp hd) residue h
  omega

/-- For z = 2 modulo 3, remove the six prohibited coordinates at the proxy
rate 1/Z.  Both the occupied and the prohibited coordinates are charged to
the same upper envelope before subtraction. -/
theorem omitted_mass_six_holes {w z Z K I : ℕ} (hw : 2 < w) (hz : w < z)
    (hZ : 1 < Z) (hZz : Z ≤ z) (residue : z%3=2) (donors : Finset ℕ)
    (supported : ∀ p ∈ donors, terminal w z p)
    (evenSucc : ∀ p ∈ donors, 2 ∣ p+1)
    (hidden : ∀ p ∈ donors, omitted K I (exponents w z p))
    (primes : ∀ p ∈ donors, p.Prime) (large : ∀ p ∈ donors, 3 < p) :
    ∑ p ∈ donors, WitegTerminalCap.cost p ≤
      budget K I (1/(w:ℚ)) (1/(Z:ℚ)) - (1365/1024:ℚ)*(1/(Z:ℚ)) := by
  let e := exponents w z
  let X := donors.image e
  have disj : Disjoint X holes := holes_disjoint hw hz residue donors supported primes large
  have wr := reciprocal_rate (by exact_mod_cast (show 1 < w by omega) : (1:ℚ) < w) (le_refl _)
  have Zr := reciprocal_rate (by exact_mod_cast hZ : (1:ℚ) < Z) (le_refl _)
  have covered : ∀ x ∈ X ∪ holes, 0 < x.1 ∧ omitted K I x := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
      exact ⟨positive_binary_index (w:=w) (z:=z) (evenSucc p hp), hidden p hp⟩
    · obtain ⟨hk,_,_,hj⟩ := hole_facts h
      exact ⟨hk, Or.inl (by omega)⟩
  have h := coordinate_budget wr.1 wr.2.2 Zr.1 Zr.2.2 (X ∪ holes)
    (fun x hx => (covered x hx).1) (fun x hx => (covered x hx).2)
  rw [Finset.sum_union disj, holes_weight] at h
  exact (actual_le_coordinate_sum hw hz hZ hZz donors supported).trans (le_sub_iff_add_le.mpr h)

#print axioms cost_eq_weight
#print axioms mem_box
#print axioms geom_sum
#print axioms weight_box
#print axioms union_sum_le
#print axioms weight_nonneg
#print axioms coordinate_budget
#print axioms actual_le_coordinate_sum
#print axioms omitted_mass_le
#print axioms hole_facts
#print axioms holes_weight
#print axioms holes_disjoint
#print axioms omitted_mass_six_holes
end WitegTerminalMass
