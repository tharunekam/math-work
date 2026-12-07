import Mathlib

namespace Erdos132.SpecializedReciprocals

/-- Algebra retained by mapping all inverse displacements into a field. -/
structure Data (ι k : Type*) [Field k] where
  r : ι → ι → k
  diag (i) : r i i = 0
  flip (i j) : r j i = -r i j
  triangle (i j t) : i ≠ j → j ≠ t → i ≠ t →
    r i j * r j t = r i t * (r i j + r j t)

variable {ι k : Type*} [Field k]

def Data.sameBlock (s : Data ι k) (i j : ι) : Prop := i = j ∨ s.r i j ≠ 0

theorem Data.symmetric (s : Data ι k) {i j : ι} (h : s.sameBlock i j) : s.sameBlock j i := by
  rcases h with e | e
  · exact Or.inl e.symm
  · exact Or.inr (by rw [s.flip i j]; exact neg_ne_zero.mpr e)

theorem Data.transitive (s : Data ι k) {i j t : ι} (a : s.sameBlock i j)
    (b : s.sameBlock j t) : s.sameBlock i t := by
  by_cases e : i = t
  · exact Or.inl e
  rcases a with h | h
  · subst j; exact b
  rcases b with g | g
  · subst t; exact Or.inr h
  apply Or.inr
  intro z
  have ij : i ≠ j := by intro eq; subst j; exact h (s.diag i)
  have jt : j ≠ t := by intro eq; subst t; exact g (s.diag j)
  have eq := s.triangle i j t ij jt e
  rw [z,zero_mul] at eq
  exact (mul_ne_zero h g) eq

def Data.blockSetoid (s : Data ι k) : Setoid ι where
  r := s.sameBlock
  iseqv := ⟨fun i => Or.inl rfl, fun h => s.symmetric h, fun a b => s.transitive a b⟩

def Data.coordinate (s : Data ι k) (base i : ι) : k := (s.r i base)⁻¹

theorem Data.difference (s : Data ι k) {base i j : ι}
    (ia : s.sameBlock i base) (ja : s.sameBlock j base) :
    s.coordinate base i - s.coordinate base j = (s.r i j)⁻¹ := by
  unfold Data.coordinate
  by_cases eq : i = j
  · subst j; simp [s.diag]
  by_cases ib : i = base
  · subst i; rw [s.diag,inv_zero,zero_sub,s.flip j base,inv_neg]
  by_cases jb : j = base
  · subst j; simp [s.diag]
  have ni := ia.resolve_left ib
  have nj := ja.resolve_left jb
  have nij := (s.transitive ia (s.symmetric ja)).resolve_left eq
  have tri := s.triangle i j base eq jb ib
  field_simp [ni,nj,nij] <;> linear_combination tri

theorem Data.coordinate_injective (s : Data ι k) {base i j : ι}
    (ia : s.sameBlock i base) (ja : s.sameBlock j base)
    (eq : s.coordinate base i = s.coordinate base j) : i = j := by
  by_contra ne
  have nij := (s.transitive ia (s.symmetric ja)).resolve_left ne
  have d := s.difference ia ja
  rw [eq,sub_self] at d
  exact (inv_ne_zero nij) d.symm

section Specialize

variable {K : Type*} [Field K] (R : Subring K) (h : R →+* k)
    (z : ι → K) (inj : Function.Injective z)
    (mem : ∀ i j, (z i - z j)⁻¹ ∈ R)

def specialized : Data ι k where
  r i j := h ⟨(z i-z j)⁻¹,mem i j⟩
  diag i := by
    have eq : (⟨(z i-z i)⁻¹,mem i i⟩ : R) = 0 := by ext; simp
    rw [eq,map_zero]
  flip i j := by
    rw [←map_neg]
    apply congrArg h
    apply Subtype.ext
    change (z j-z i)⁻¹ = -((z i-z j)⁻¹)
    rw [←inv_neg,neg_sub]
  triangle i j t ij jt it := by
    rw [←map_add,←map_mul,←map_mul]
    apply congrArg h
    apply Subtype.ext
    change (z i-z j)⁻¹ * (z j-z t)⁻¹ = (z i-z t)⁻¹ * ((z i-z j)⁻¹ + (z j-z t)⁻¹)
    field_simp [sub_ne_zero.mpr (inj.ne ij),sub_ne_zero.mpr (inj.ne jt),sub_ne_zero.mpr (inj.ne it)] <;> ring

end Specialize

#print axioms Data.symmetric
#print axioms Data.transitive
#print axioms Data.blockSetoid
#print axioms Data.difference
#print axioms Data.coordinate_injective
#print axioms specialized

end Erdos132.SpecializedReciprocals
