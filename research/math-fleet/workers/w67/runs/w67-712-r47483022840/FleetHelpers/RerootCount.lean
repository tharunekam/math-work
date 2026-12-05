import FleetHelpers.CyclicOccupancy
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Fin.Basic

/-! Counting colour assignments by the unique cyclic shift which satisfies the prefix condition. -/

namespace FleetHelpers.RerootCount

open Finset FleetHelpers.CyclicOccupancy

theorem tally {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (p : α → Prop) [DecidablePred p] (rotate : ι → Equiv.Perm α)
    (unique : ∀ x, ∃! j, p (rotate j x)) :
    Fintype.card ι * (univ.filter p).card = Fintype.card α := by
  have col (x : α) : (univ.filter (fun i => p (rotate i x))).card = 1 := by
    obtain ⟨j,hj,one⟩ := unique x
    have eq : univ.filter (fun i => p (rotate i x)) = {j} := by
      ext i
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      exact ⟨fun h => one _ h,fun e => e ▸ hj⟩
    rw [eq,card_singleton]
  have row (j : ι) : (univ.filter (fun x => p (rotate j x))).card = (univ.filter p).card := by
    let e := rotate j
    have eq : (univ.filter (fun x => p (e x))).map e.toEmbedding = univ.filter p := by
      ext y
      constructor
      · intro h
        obtain ⟨x,hx,rfl⟩ := mem_map.mp h
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
      · intro h
        exact mem_map.mpr ⟨e.symm y,mem_filter.mpr ⟨mem_univ _,by simpa using (mem_filter.mp h).2⟩,
          e.apply_symm_apply y⟩
    simpa only [card_map] using congrArg Finset.card eq
  calc
    _ = ∑ _j : ι, (univ.filter p).card := by simp
    _ = ∑ j : ι, (univ.filter fun x => p (rotate j x)).card := sum_congr rfl (fun j _ => (row j).symm)
    _ = ∑ x : α, (univ.filter fun j => p (rotate j x)).card := by simp only [card_filter]; exact sum_comm
    _ = ∑ _x : α, 1 := sum_congr rfl (fun x _ => col x)
    _ = _ := by simp

variable {n : ℕ} [NeZero n]

def shift (j : Fin n) : Equiv.Perm (Fin (n+1) → Fin n) where
  toFun f := fun x => f x-j
  invFun f := fun x => f x+j
  left_inv f := by funext x; simp
  right_inv f := by funext x; simp

def occupancy (f : Fin (n+1) → Fin n) (i : ℕ) : ℕ :=
  (univ.filter fun x => f x = Fin.ofNat n i).card

private theorem all_counts (f : Fin (n+1) → Fin n) :
    ∑ i ∈ range n, occupancy f i = n+1 := by
  rw [← Fin.sum_univ_eq_sum_range]
  change (∑ i : Fin n, (univ.filter fun x => f x = Fin.ofNat n i.val).card) = _
  simp only [Fin.ofNat_val_eq_self, card_filter]
  rw [sum_comm]
  simp

private theorem shifted_count (f : Fin (n+1) → Fin n) (j : Fin n) (t : ℕ) :
    occupancy (shift j f) t = occupancy f (j.val+t) := by
  have add : Fin.ofNat n t + j = Fin.ofNat n (j.val+t) := by
    apply Fin.ext
    simp [Fin.val_add, Nat.add_comm, Nat.add_mod]
  unfold occupancy
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro x _
  change (f x - j = Fin.ofNat n t) ↔ f x = Fin.ofNat n (j.val+t)
  rw [sub_eq_iff_eq_add,add]

private theorem periodic (f : Fin (n+1) → Fin n) (t : ℕ) :
    occupancy f (t%n) = occupancy f t := by
  unfold occupancy
  have eq : Fin.ofNat n (t%n) = Fin.ofNat n t := by apply Fin.ext; simp
  rw [eq]

theorem shifted_window (f : Fin (n+1) → Fin n) (j : Fin n) (s : ℕ) :
    window n (occupancy (shift j f)) 0 s = window n (occupancy f) j.val s := by
  unfold window
  apply sum_congr rfl
  intro t _
  rw [zero_add,periodic,shifted_count,periodic]

def Qualifies (f : Fin (n+1) → Fin n) : Prop :=
  ∀ s : Fin (n+1), 0 < s.val → s.val < window n (occupancy f) 0 s.val

instance (f : Fin (n+1) → Fin n) : Decidable (Qualifies f) := by unfold Qualifies; infer_instance

theorem qualifies_iff (f : Fin (n+1) → Fin n) (j : Fin n) :
    Qualifies (shift j f) ↔ Admissible n (occupancy f) j.val := by
  constructor
  · intro h
    refine ⟨j.isLt,?_⟩
    intro s hs sn
    simpa only [shifted_window] using h (⟨s,by omega⟩ : Fin (n+1)) hs
  · intro h s hs
    rw [shifted_window]
    exact h.2 _ hs (by omega)

theorem number_of_patterns (n : ℕ) [NeZero n] :
    (univ.filter (fun f : Fin (n+1) → Fin n => Qualifies f)).card = n^n := by
  have single (f : Fin (n+1) → Fin n) : ∃! j : Fin n, Qualifies (shift j f) := by
    obtain ⟨j,hj,uniq⟩ := exists_unique_admissible (Nat.pos_of_ne_zero (NeZero.ne n)) (occupancy f) (all_counts f)
    let a : Fin n := ⟨j,hj.1⟩
    refine ⟨a,(qualifies_iff f a).mpr hj,?_⟩
    intro b hb
    exact Fin.ext (uniq _ ((qualifies_iff f b).mp hb))
  have count := tally (fun f : Fin (n+1) → Fin n => Qualifies f) shift single
  simp only [Fintype.card_fin,Fintype.card_fun,pow_succ] at count
  have target : n * (univ.filter (fun f : Fin (n+1) → Fin n => Qualifies f)).card = n*n^n := by
    simpa only [Nat.mul_comm (n^n)] using count
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne n)) target

end FleetHelpers.RerootCount
