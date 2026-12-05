import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace W91.SidonDerivativeOmission

/-- A difference around a finite group sums to zero over the whole domain. -/
theorem derivative_sum_zero {G H : Type*} [Fintype G] [AddCommGroup G] [AddCommGroup H]
    (f : G → H) (a : G) : (∑ x : G, (f (x+a)-f x)) = 0 := by
  have hshift : (∑ x : G, f (x+a)) = ∑ x : G, f x := (Equiv.addRight a).sum_comp f
  rw [Finset.sum_sub_distrib,hshift,sub_self]

/-- In consecutive-size finite groups an injective derivative omits the total
sum of all codomain elements. -/
theorem complement_derivative_image {G H : Type*} [Fintype G] [Fintype H]
    [AddCommGroup G] [AddCommGroup H] [DecidableEq H]
    (f : G → H) (a : G) (hi : Function.Injective (fun x => f (x+a)-f x))
    (hsize : Fintype.card G + 1 = Fintype.card H) :
    Finset.univ \ Finset.univ.image (fun x => f (x+a)-f x) = {∑ y : H, y} := by
  classical
  let g := fun x : G => f (x+a)-f x
  let T := Finset.univ.image g
  have ht : T.card = Fintype.card G := by
    change (Finset.univ.image g).card = _
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ]
  have hc : (Finset.univ \ T).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, ht]
    omega
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hc
  have hsum : (∑ y ∈ T, y) = 0 := by
    calc
      _ = ∑ x : G, g x := Finset.sum_image hi.injOn
      _ = 0 := derivative_sum_zero f a
  have hsplit := Finset.sum_sdiff (f := fun y : H => y) (Finset.subset_univ T)
  rw [hz,Finset.sum_singleton,hsum,add_zero] at hsplit
  change Finset.univ \ T = _
  rw [hz,hsplit]

/-- Sidonicity of the full graph suffices; f may take repeated values. -/
theorem injective_derivative_of_graph {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G → H) (hg : IsSidon (Set.range (fun x : G => (x,f x))))
    {a : G} (ha : a ≠ 0) : Function.Injective (fun x => f (x+a)-f x) := by
  intro x y he
  have hadd : (x+a, f (x+a)) + (y, f y) = (y+a, f (y+a)) + (x, f x) := by
    apply Prod.ext
    · change x+a+y = y+a+x
      abel
    · exact sub_eq_sub_iff_add_eq_add.mp he
  obtain h | h := hg _ ⟨x+a,rfl⟩ _ ⟨y+a,rfl⟩ _ ⟨y,rfl⟩ _ ⟨x,rfl⟩ hadd
  · exact add_right_cancel (congrArg Prod.fst h.1)
  · have hz : x+a = x := congrArg Prod.fst h.1
    have har : a = 0 := add_left_cancel (show x+a = x+0 by simpa using hz)
    exact False.elim (ha har)

/-- The total sum of the cyclic group is the class of the ordinary triangular number. -/
theorem total_zmod (n : ℕ) [NeZero n] :
    (∑ x : ZMod n, x) = ((n*(n-1)/2 : ℕ) : ZMod n) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k =>
    have h : (∑ x : ZMod (k+1), x) = ∑ i ∈ Finset.range (k+1), (i : ZMod (k+1)) := by
      rw [Finset.sum_range]
      apply Finset.sum_congr rfl
      intro i _
      change i = ((i.val : ℕ) : Fin (k+1))
      exact (Fin.cast_val_eq_self i).symm
    rw [h,← Nat.cast_sum,Finset.sum_range_id]

theorem total_zmod_odd (k : ℕ) : (∑ x : ZMod (2*k+1), x) = 0 := by
  rw [total_zmod]
  have h : (2*k+1)*(2*k+1-1)/2 = (2*k+1)*k := by
    rw [Nat.add_sub_cancel]
    rw [show (2*k+1)*(2*k) = ((2*k+1)*k)*2 by ring, Nat.mul_div_cancel _ (by decide)]
  rw [h,Nat.cast_mul,ZMod.natCast_self,zero_mul]

theorem total_zmod_even (k : ℕ) :
    (∑ x : ZMod (2*(k+1)), x) = (k+1 : ℕ) := by
  letI : NeZero (2*(k+1)) := ⟨by omega⟩
  rw [total_zmod]
  have h1 : 2*(k+1)*(2*(k+1)-1)/2 = (k+1)*(2*(k+1)-1) := by
    rw [show 2*(k+1)*(2*(k+1)-1) = ((k+1)*(2*(k+1)-1))*2 by ring,
      Nat.mul_div_cancel _ (by decide)]
  have h2 : (k+1)*(2*(k+1)-1) = k*(2*(k+1))+(k+1) := by
    rw [show 2*(k+1)-1 = 2*k+1 by omega]
    ring
  rw [h1,h2,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_add]

/-- At every nonzero lag of a complete Sidon graph of even height, precisely
the antipodal element is absent from the difference row. -/
theorem omitted_half_even (k : ℕ) (f : ZMod (2*k+1) → ZMod (2*(k+1)))
    (hg : IsSidon (Set.range (fun x => (x,f x)))) (a : ZMod (2*k+1)) (ha : a ≠ 0) :
    Finset.univ \ Finset.univ.image (fun x => f (x+a)-f x) = {((k+1 : ℕ) : ZMod (2*(k+1)))} := by
  letI : NeZero (2*(k+1)) := ⟨by omega⟩
  have hsize : Fintype.card (ZMod (2*k+1))+1 = Fintype.card (ZMod (2*(k+1))) := by
    rw [ZMod.card,ZMod.card]
    omega
  rw [complement_derivative_image f a (injective_derivative_of_graph f hg ha) hsize, total_zmod_even]

end W91.SidonDerivativeOmission
