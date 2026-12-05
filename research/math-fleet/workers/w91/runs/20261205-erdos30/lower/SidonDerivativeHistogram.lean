import SidonDerivativeOmission
import Mathlib.Tactic

open scoped BigOperators

namespace W91.SidonDerivativeHistogram

open W91.SidonDerivativeOmission

theorem derivative_mem_iff {G H : Type*} [Fintype G] [Fintype H]
    [AddCommGroup G] [AddCommGroup H] [DecidableEq H]
    (f : G → H) (a : G) (hi : Function.Injective (fun x => f (x+a)-f x))
    (hsize : Fintype.card G+1 = Fintype.card H) (z : H) :
    z ∈ Finset.univ.image (fun x => f (x+a)-f x) ↔ z ≠ ∑ y : H, y := by
  classical
  have h := Finset.ext_iff.mp (complement_derivative_image f a hi hsize) z
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton] at h
  tauto

/-- The exact number of appearances of a prescribed residue at a nonzero lag. -/
theorem row_count {G H : Type*} [Fintype G] [Fintype H]
    [AddCommGroup G] [AddCommGroup H] [DecidableEq H]
    (f : G → H) (hg : IsSidon (Set.range (fun x => (x,f x))))
    (hsize : Fintype.card G+1 = Fintype.card H) {a : G} (ha : a ≠ 0) (z : H) :
    (∑ x : G, if f (x+a)-f x = z then 1 else 0) =
      (if z = ∑ y : H, y then 0 else 1 : ℕ) := by
  classical
  let d := fun x : G => f (x+a)-f x
  let T := Finset.univ.image d
  let w := fun y : H => if y = z then (1 : ℕ) else 0
  have hi := injective_derivative_of_graph f hg ha
  have hm : z ∈ T ↔ z ≠ ∑ y : H, y := derivative_mem_iff f a hi hsize z
  calc
    _ = ∑ y ∈ T, w y := (Finset.sum_image hi.injOn).symm
    _ = if z ∈ T then w z else 0 := Finset.sum_eq_ite z (by
      intro b _ hb
      simp [w,hb])
    _ = _ := by by_cases h : z = ∑ y : H, y <;> simp [w,hm,h]

/-- The complete ordered-pair difference histogram, allowing repeated outputs. -/
theorem pair_count {G H : Type*} [Fintype G] [Fintype H]
    [AddCommGroup G] [AddCommGroup H] [DecidableEq H]
    (f : G → H) (hg : IsSidon (Set.range (fun x => (x,f x))))
    (hsize : Fintype.card G+1 = Fintype.card H) (z : H) :
    (∑ x : G, ∑ y : G, if f y-f x = z then 1 else 0) =
      (if z = ∑ y : H, y then 0 else Fintype.card G-1) +
      (if z = 0 then Fintype.card G else 0 : ℕ) := by
  classical
  let row := fun a : G => ∑ x : G, if f (x+a)-f x = z then (1 : ℕ) else 0
  have hsum : (∑ x : G, ∑ y : G, if f y-f x = z then 1 else 0) = ∑ a : G, row a := by
    calc
      _ = ∑ x : G, ∑ a : G, if f (x+a)-f x = z then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        exact ((Equiv.addLeft x).sum_comp (fun y => if f y-f x = z then (1 : ℕ) else 0)).symm
      _ = _ := Finset.sum_comm
  have hzero : row 0 = if z = 0 then Fintype.card G else 0 := by
    by_cases hz : z = 0
    · simp [row,hz]
    · simp [row,hz,Ne.symm hz]
  have hrest : (∑ a ∈ (Finset.univ.erase (0 : G)), row a) =
      if z = ∑ y : H, y then 0 else Fintype.card G-1 := by
    calc
      _ = ∑ _a ∈ (Finset.univ.erase (0 : G)), (if z = ∑ y : H, y then 0 else 1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro a ha
        exact row_count f hg hsize (Finset.mem_erase.mp ha).1 z
      _ = _ := by by_cases hz : z = ∑ y : H, y <;> simp [hz]
  rw [hsum,← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : G)),hrest,hzero]

/-- Two values of an even-height complete graph never differ by half the modulus. -/
theorem no_antipodal_pair (k : ℕ) (f : ZMod (2*k+1) → ZMod (2*(k+1)))
    (hg : IsSidon (Set.range (fun x => (x,f x)))) (x y : ZMod (2*k+1)) :
    f y-f x ≠ ((k+1 : ℕ) : ZMod (2*(k+1))) := by
  have hpos : ((k+1 : ℕ) : ZMod (2*(k+1))) ≠ 0 := by
    intro he
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (show k+1 < 2*(k+1) by omega),ZMod.val_zero] at hv
    omega
  by_cases hxy : y = x
  · subst y
    simpa only [sub_self] using Ne.symm hpos
  · have ha : y-x ≠ 0 := sub_ne_zero.mpr hxy
    have hi := injective_derivative_of_graph f hg ha
    have hs : Fintype.card (ZMod (2*k+1))+1 = Fintype.card (ZMod (2*(k+1))) := by
      rw [ZMod.card,ZMod.card]
      omega
    have hm := (derivative_mem_iff f (y-x) hi hs (f y-f x)).mp
      (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,by rw [show x+(y-x) = y by abel]⟩)
    simpa only [total_zmod_even] using hm

/-- At most half of the codomain is occupied, even when multiplicities are unrestricted. -/
theorem image_card_le_half (k : ℕ) (f : ZMod (2*k+1) → ZMod (2*(k+1)))
    (hg : IsSidon (Set.range (fun x => (x,f x)))) :
    (Finset.univ.image f).card ≤ k+1 := by
  classical
  let S := Finset.univ.image f
  let m : ZMod (2*(k+1)) := (k+1 : ℕ)
  let T := S.image (fun v => v+m)
  have hd : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro v hv ht
    obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hv
    obtain ⟨w,hw,hwv⟩ := Finset.mem_image.mp ht
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hw
    apply no_antipodal_pair k f hg x y
    change f y-f x = m
    rw [hy,hx,← hwv]
    abel
  have hT : T.card = S.card := Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)
  have hbound := Finset.card_le_univ (S ∪ T)
  rw [Finset.card_union_of_disjoint hd,hT,ZMod.card] at hbound
  change S.card ≤ k+1
  omega

end W91.SidonDerivativeHistogram
