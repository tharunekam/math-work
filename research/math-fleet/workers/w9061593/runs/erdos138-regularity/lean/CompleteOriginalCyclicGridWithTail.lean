import OriginalCyclicGridBasics

namespace E138Regularity.Higher
open Finset

/-- The extra last slot is the actual short remainder, and may be empty.
Earlier full slots agree exactly with the positive grid used by the inverse
argument. This form also partitions every inactive and residual site. -/
def completeGridSlotLength (p K : ℕ) (b : Fin (p/K+1)) : ℕ :=
  if b.val<p/K then K else p%K

private theorem euclidean_grid_index (p K : ℕ) : (p/K)*K+p%K=p := by
  calc
    _ = p%K+K*(p/K) := by ac_rfl
    _ = _ := Nat.mod_add_div _ _

theorem complete_grid_slot_le (p K : ℕ) (kp : 0<K) (b : Fin (p/K+1)) :
    completeGridSlotLength p K b≤K := by
  unfold completeGridSlotLength
  split
  · exact le_rfl
  · exact (Nat.mod_lt _ kp).le

theorem complete_grid_slot_inside (p K : ℕ) (b : Fin (p/K+1)) (j : Fin (completeGridSlotLength p K b)) :
    b.val*K+j.val<p := by
  by_cases old : b.val<p/K
  · have localBound : j.val<K := by simpa only [completeGridSlotLength,if_pos old] using j.isLt
    calc
      _ < b.val*K+K := Nat.add_lt_add_left localBound _
      _ = (b.val+1)*K := (Nat.succ_mul _ _).symm
      _ ≤ (p/K)*K := Nat.mul_le_mul_right K old
      _ ≤ p := Nat.div_mul_le_self p K
  · have last : b.val=p/K := by have hb := b.isLt; omega
    have localBound : j.val<p%K := by simpa only [completeGridSlotLength,if_neg old] using j.isLt
    calc
      _ < b.val*K+p%K := Nat.add_lt_add_left localBound _
      _ = p := by rw [last,euclidean_grid_index]

/-- Exact complete bijection, with no overlapping or hypothetical inactive
points and with the same physical translate and nonzero step. -/
noncomputable def complete_cyclic_grid_with_tail {p K : ℕ} [Fact p.Prime]
    (kp : 0<K) (a q : ZMod p) (nonzero : q≠0) :
    ((b : Fin (p/K+1)) × Fin (completeGridSlotLength p K b)) ≃ ZMod p := by
  classical
  let coordinate (z : (b : Fin (p/K+1)) × Fin (completeGridSlotLength p K b)) :=
    a+q*((z.1.val*K+z.2.val:ℕ):ZMod p)
  apply Equiv.ofBijective coordinate
  constructor
  · rintro ⟨b,i⟩ ⟨c,j⟩ same
    change a+q*((b.val*K+i.val:ℕ):ZMod p)=a+q*((c.val*K+j.val:ℕ):ZMod p) at same
    have natural := congrArg ZMod.val (mul_left_cancel₀ nonzero (add_left_cancel same))
    rw [ZMod.val_natCast_of_lt (complete_grid_slot_inside p K b i),
      ZMod.val_natCast_of_lt (complete_grid_slot_inside p K c j)] at natural
    obtain ⟨z,t⟩ := short_grid_index_unique K b.val c.val i.val j.val
      (i.isLt.trans_le (complete_grid_slot_le p K kp b)) (j.isLt.trans_le (complete_grid_slot_le p K kp c)) natural
    have equal : b=c := Fin.ext z
    subst c
    have sameFin : i=j := Fin.ext t
    subst j
    rfl
  · intro x
    let y := (x-a)/q
    let b : Fin (p/K+1) := ⟨y.val/K,Nat.lt_succ_of_le (Nat.div_le_div_right y.val_lt.le)⟩
    have h : y.val%K<completeGridSlotLength p K b := by
      by_cases old : b.val<p/K
      · simpa only [completeGridSlotLength,if_pos old] using Nat.mod_lt y.val kp
      · have last : y.val/K=p/K := by
          change ¬y.val/K<p/K at old
          exact le_antisymm (Nat.div_le_div_right y.val_lt.le) (Nat.le_of_not_gt old)
        rw [completeGridSlotLength,if_neg old]
        have e₁ := euclidean_grid_index y.val K
        have e₂ := euclidean_grid_index p K
        rw [last] at e₁
        have yp := y.val_lt
        omega
    let i : Fin (completeGridSlotLength p K b) := ⟨y.val%K,h⟩
    refine ⟨⟨b,i⟩,?_⟩
    change a+q*((y.val/K*K+y.val%K:ℕ):ZMod p)=x
    rw [euclidean_grid_index,ZMod.natCast_zmod_val]
    dsimp only [y]
    field_simp [nonzero]
    ring

theorem complete_grid_slots_budget {p K : ℕ} (fit : K≤p) : (p/K+1)*K≤2*p := by
  rw [Nat.succ_mul]
  have h := Nat.div_mul_le_self p K
  omega

end E138Regularity.Higher
