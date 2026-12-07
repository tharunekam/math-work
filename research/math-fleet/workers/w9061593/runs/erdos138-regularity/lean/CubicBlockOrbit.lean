import CubicGrid
import CubicStraightening

namespace E138Regularity.Straightening

open Finset

/-- In a prime cyclic group a nonzero difference cannot acquire the zero
integer representative when multiplied by a positive number below the modulus. -/
theorem residue_ne_zero {p r c : ℕ} (hp : p.Prime) (hr : 0 < r ∧ r < p)
    (hc : 0 < c ∧ c < p) {t d : ℤ} (eqn : (r:ℤ)*c = t*p+d) : d ≠ 0 := by
  intro hd
  have h : (p:ℤ) ∣ (r:ℤ)*c := ⟨t, by simpa only [hd,add_zero,mul_comm t] using eqn⟩
  have hh : p ∣ r*c := by exact_mod_cast h
  rcases hp.dvd_mul.mp hh with h|h
  · exact (not_le_of_gt hr.2) (Nat.le_of_dvd hr.1 h)
  · exact (not_le_of_gt hc.2) (Nat.le_of_dvd hc.1 h)

/-- Changing from the global orbit parameter to a block's local index changes
the cyclic common difference from c to its small signed representative d. -/
theorem orbit_in_block (a c p t r W b v j : ℤ) (d : ℤ) (e : r*c = t*p+d) :
    (a+(v+r*(j+W*b))*c)%p =
      (((a+(v+r*(W*b))*c)%p)+j*d)%p := by
  let start := a+(v+r*(W*b))*c
  have algebra : a+(v+r*(j+W*b))*c = (start+j*d)+(j*t)*p := by
    dsimp [start]
    linear_combination j*e
  rw [algebra]
  simp only [Int.add_mul_emod_self_right]
  exact (Int.emod_add_emod _ _ _).symm

/-- The portion of a residue-class block that occurs before the cyclic
window ends is an initial index interval (possibly empty). -/
theorem active_positions (L r W b v : ℕ) :
    let A : Finset ℕ := (range W).filter (fun j : ℕ => v+r*(j+W*b) < L)
    A = ∅ ∨ ∃ e : ℕ, e < W ∧ A = Icc 0 e := by
  classical
  intro A
  rcases A.eq_empty_or_nonempty with h|h
  · exact Or.inl h
  right
  let e := A.max' h
  have he : e ∈ A := max'_mem A h
  have member (j : ℕ) : j ∈ A ↔ j < W ∧ v+r*(j+W*b)<L := by
    simp only [A,mem_filter,mem_range]
  obtain ⟨hew,hem⟩ := (member e).mp he
  refine ⟨e,hew,?_⟩
  ext j
  constructor
  · intro hj
    exact mem_Icc.mpr ⟨Nat.zero_le _,le_max' A _ hj⟩
  · intro hj
    have hje := (mem_Icc.mp hj).2
    apply (member j).mpr
    refine ⟨hje.trans_lt hew,?_⟩
    exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left r
      (Nat.add_le_add_right hje _)) v) hem

/-- Intersecting the indices allowed by the window and by the support
still gives at most one actual interval per lift. -/
theorem clip_lift {W : ℕ} {A B : Finset ℕ}
    (block : A = ∅ ∨ ∃ e, e < W ∧ A = Icc 0 e)
    (lift : B = ∅ ∨ ∃ c f, c ≤ f ∧ f < W ∧ B = Icc c f) :
    A ∩ B = ∅ ∨ ∃ c f, c ≤ f ∧ f < W ∧ A ∩ B = Icc c f := by
  rcases block with rfl|⟨e,he,rfl⟩
  · simp
  rcases lift with rfl|⟨c,f,hcf,hf,rfl⟩
  · simp
  by_cases hc : c ≤ min e f
  · right
    refine ⟨c,min e f,hc,(min_le_left _ _).trans_lt he,?_⟩
    ext j
    simp only [mem_inter,mem_Icc]
    omega
  · left
    apply eq_empty_iff_forall_notMem.mpr
    intro j
    simp only [mem_inter,mem_Icc]
    omega

/-- The actual indices of one straightened orbit piece form a single integer
index interval after both the original length bound and the support cut. -/
theorem supported_piece (L r W b v : ℕ) (x d n p M : ℤ) :
    let S : Finset ℕ := (range W).filter (fun j : ℕ => v+r*(j+W*b)<L ∧
      n*p+1 ≤ x+(j:ℤ)*d ∧ x+(j:ℤ)*d ≤ n*p+M)
    S = ∅ ∨ ∃ u z, u ≤ z ∧ z < W ∧ S = Icc u z := by
  classical
  intro S
  let A : Finset ℕ := (range W).filter (fun j : ℕ => v+r*(j+W*b)<L)
  let B : Finset ℕ := (range W).filter (fun j : ℕ =>
    n*p+1 ≤ x+(j:ℤ)*d ∧ x+(j:ℤ)*d ≤ n*p+M)
  have splits : S = A ∩ B := by
    ext j
    simp only [S,A,B,mem_filter,mem_inter]
    tauto
  rw [splits]
  exact clip_lift (active_positions L r W b v) (interval_positions W x d _ _)

/-- Integer realization of the representatives used by the cyclic inverse
theorem. The arithmetic proof on integers can therefore be applied with c=q.val. -/
theorem cyclic_val {p : ℕ} [NeZero p] (a q : ZMod p) (j : ℕ) :
    ((a+(j:ZMod p)*q).val : ℤ) = ((a.val:ℤ) + (j:ℤ)*q.val) % (p:ℤ) := by
  have eq : ((a.val+j*q.val : ℕ):ZMod p) = a+(j:ZMod p)*q := by
    push_cast
    simp
  calc
    _ = (((a.val+j*q.val) % p : ℕ):ℤ) := by rw [← eq, ZMod.val_natCast]
    _ = _ := by norm_cast

end E138Regularity.Straightening
