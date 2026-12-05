import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace W91.SidonTransversalParity

/-- Folding translates back onto a transversal preserves its sum.
The rejected translates each contribute one extra antipodal shift. -/
theorem transversal_sum {H : Type*} [AddCommGroup H] [DecidableEq H]
    (S : Finset H) (t r : H) (horbit : ∀ u, u+t ∈ S ↔ u ∉ S) :
    S.card • r + (S.filter (fun u => u+r ∉ S)).card • t = 0 := by
  classical
  let p := fun u : H => if u+r ∈ S then u+r else u+r+t
  have hsub : S.image p ⊆ S := by
    intro z hz
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hz
    by_cases hu : u+r ∈ S
    · simpa [p,hu] using hu
    · simpa [p,hu] using (horbit (u+r)).mpr hu
  have hinj : Set.InjOn p (S : Set H) := by
    intro u hu v hv he
    by_cases hU : u+r ∈ S
    · by_cases hV : v+r ∈ S
      · exact add_right_cancel (by simpa [p,hU,hV] using he : u+r = v+r)
      · have hh : u+r = v+r+t := by simpa [p,hU,hV] using he
        have huv : u = v+t := add_right_cancel (show u+r = (v+t)+r by simpa [add_right_comm] using hh)
        exact False.elim (((horbit v).mp (huv ▸ hu)) hv)
    · by_cases hV : v+r ∈ S
      · have hh : v+r = u+r+t := by simpa [p,hU,hV] using he.symm
        have hvu : v = u+t := add_right_cancel (show v+r = (u+t)+r by simpa [add_right_comm] using hh)
        exact False.elim (((horbit u).mp (hvu ▸ hv)) hu)
      · have hh : (u+r)+t = (v+r)+t := by simpa [p,hU,hV] using he
        exact add_right_cancel (add_right_cancel hh)
  have himg : S.image p = S :=
    Finset.eq_of_subset_of_card_le hsub (Finset.card_image_of_injOn hinj).ge
  have hperm : (∑ u ∈ S, p u) = ∑ u ∈ S, u := by
    calc
      _ = ∑ z ∈ S.image p, z := (Finset.sum_image hinj).symm
      _ = _ := by rw [himg]
  have hfold : (∑ u ∈ S, p u) = (∑ u ∈ S, u) + (S.card • r + (S.filter (fun u => u+r ∉ S)).card • t) := by
    calc
      _ = ∑ u ∈ S, ((u+r)+(if u+r ∉ S then t else 0)) := by
        apply Finset.sum_congr rfl
        intro u _
        by_cases h : u+r ∈ S <;> simp [p,h]
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,← Finset.sum_filter,Finset.sum_const,add_assoc]
  exact add_left_cancel (show (∑ u ∈ S, u) + (S.card • r + (S.filter (fun u => u+r ∉ S)).card • t) =
      (∑ u ∈ S, u)+0 by rw [←hfold,hperm,add_zero])

/-- An antipodal transversal rejects a number of r-translates congruent to r modulo two. -/
theorem crossing_parity (m : ℕ) (hm : 0 < m) (S : Finset (ZMod (2*m)))
    (hs : S.card = m) (ht : ∀ u : ZMod (2*m), u+(m : ℕ) ∈ S ↔ u ∉ S) (r : ℕ) :
    (S.filter (fun u => u+(r : ℕ) ∉ S)).card % 2 = r % 2 := by
  let c := (S.filter (fun u => u+(r : ℕ) ∉ S)).card
  have h := transversal_sum S (m : ℕ) (r : ℕ) ht
  rw [hs] at h
  have he : (((m*r+c*m : ℕ) : ZMod (2*m))) = 0 := by
    simpa only [c,Nat.cast_add,Nat.cast_mul,nsmul_eq_mul] using h
  obtain ⟨q,hq⟩ := (ZMod.natCast_eq_zero_iff _ _).mp he
  have hmqr : m*(r+c) = m*(2*q) := by
    calc
      _ = m*r+c*m := by ring
      _ = (2*m)*q := hq
      _ = _ := by ring
  have hrc := Nat.eq_of_mul_eq_mul_left hm hmqr
  change c % 2 = r % 2
  omega

/-- The equivalent formula for the number of translates staying in the chosen transversal. -/
theorem overlap_parity (m : ℕ) (hm : 0 < m) (S : Finset (ZMod (2*m)))
    (hs : S.card = m) (ht : ∀ u : ZMod (2*m), u+(m : ℕ) ∈ S ↔ u ∉ S) (r : ℕ) :
    (m - (S.filter (fun u => u+(r : ℕ) ∈ S)).card) % 2 = r % 2 := by
  have hcount := Finset.card_filter_add_card_filter_not (s := S) (fun u => u+(r : ℕ) ∈ S)
  rw [hs] at hcount
  have he := crossing_parity m hm S hs ht r
  omega

end W91.SidonTransversalParity
