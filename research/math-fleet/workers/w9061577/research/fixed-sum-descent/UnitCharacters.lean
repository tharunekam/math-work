import Mathlib

namespace W9061577.UnitCharacters

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Two projected independent columns span a space of dimension at most two. -/
theorem projected_pair_span [FiniteDimensional K V] (hfin : Module.finrank K V ≤ 2)
    (u v : V) (a b : V →ₗ[K] K) (hd : a u*b v-a v*b u ≠ 0) :
    Submodule.span K (Set.range (![u,v] : Fin 2 → V)) = ⊤ := by
  have hi : LinearIndependent K (![u,v] : Fin 2 → V) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have h : c 0 • u+c 1 • v=0 := by simpa [Fin.sum_univ_two] using hc
    have ha : c 0*a u+c 1*a v=0 := by simpa using congrArg a h
    have hb : c 0*b u+c 1*b v=0 := by simpa using congrArg b h
    have hu : c 0*(a u*b v-a v*b u)=0 := by linear_combination (b v)*ha-(a v)*hb
    have hv : c 1*(a u*b v-a v*b u)=0 := by linear_combination (a u)*hb-(b u)*ha
    have x := (mul_eq_zero.mp hu).resolve_right hd
    have y := (mul_eq_zero.mp hv).resolve_right hd
    fin_cases i
    · exact x
    · exact y
  have hdim : 2 ≤ Module.finrank K V := by simpa using hi.fintype_card_le_finrank
  exact hi.span_eq_top_of_card_eq_finrank' (by simpa using (le_antisymm hdim hfin))

/-- A character that kills both generators is zero on the full vector space. -/
theorem character_zero [FiniteDimensional K V] (hfin : Module.finrank K V ≤ 2)
    (u v : V) (a b c : V →ₗ[K] K) (hd : a u*b v-a v*b u ≠ 0)
    (hu : c u=0) (hv : c v=0) : c=0 := by
  have hs : Submodule.span K (Set.range (![u,v] : Fin 2 → V)) ≤ LinearMap.ker c := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact hu
    · exact hv
  rw [projected_pair_span hfin u v a b hd] at hs
  ext x
  exact hs (show x ∈ (⊤ : Submodule K V) from trivial)

local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 163) := ⟨by norm_num⟩

theorem at_23 {W : Type*} [AddCommGroup W] [Module (ZMod 23) W]
    [FiniteDimensional (ZMod 23) W] (hdim : Module.finrank (ZMod 23) W ≤ 2)
    (u v : W) (a b c : W →ₗ[ZMod 23] ZMod 23)
    (a1 : a u=14) (a2 : a v=1) (b1 : b u=11) (b2 : b v=19)
    (cu : c u=0) (cv : c v=0) : c=0 := by
  apply character_zero hdim u v a b c _ cu cv
  rw [a1,a2,b1,b2]
  decide +kernel

theorem at_163 {W : Type*} [AddCommGroup W] [Module (ZMod 163) W]
    [FiniteDimensional (ZMod 163) W] (hdim : Module.finrank (ZMod 163) W ≤ 2)
    (u v : W) (a b c : W →ₗ[ZMod 163] ZMod 163)
    (a1 : a u=22) (a2 : a v=15) (b1 : b u=107) (b2 : b v=62)
    (cu : c u=0) (cv : c v=0) : c=0 := by
  apply character_zero hdim u v a b c _ cu cv
  rw [a1,a2,b1,b2]
  decide +kernel

end W9061577.UnitCharacters
