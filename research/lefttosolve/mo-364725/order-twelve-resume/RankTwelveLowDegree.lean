import Mathlib

/-! Arithmetic and external-slot lemmas for the ordinary physical order-twelve
proof in ORDER-TWELVE-LOW-DEGREE.md. These are candidate declarations, not a
formalization of the complete physical theorem or the original MO statement. -/
namespace MO364725.Resume.RankTwelve

theorem tight_neighborhood (d n neighbors outside incidences : ℕ)
    (hd : 4 ≤ d) (hn : n ≤ 12) (hr : d + outside ≤ n)
    (hN : 2*d ≤ neighbors) (hI : 2*neighbors ≤ incidences)
    (hcap : incidences ≤ 2*outside) :
    d = 4 ∧ n = 12 ∧ neighbors = 8 ∧ outside = 8 ∧ incidences = 16 := by
  omega

theorem removed_vertex_external {V : Type*} [DecidableEq V]
    (F C R : Finset V) (x : V) (hx : x ∈ C) (hR : R = C.erase x)
    (hr : (R \ F).card = 1) (hc : (C \ F).card = 2) : x ∈ C \ F := by
  by_contra h
  have hxf : x ∈ F := by
    simpa [Finset.mem_sdiff, hx] using h
  have heq : R \ F = C \ F := by
    ext y
    simp only [hR, Finset.mem_sdiff, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hyC⟩, hyF⟩
      exact ⟨hyC, hyF⟩
    · rintro ⟨hyC, hyF⟩
      refine ⟨⟨?_, hyC⟩, hyF⟩
      intro he
      exact hyF (by simpa [he] using hxf)
  rw [heq, hc] at hr
  omega

theorem two_external_ridges_bound {V I : Type*} [DecidableEq V] [Fintype I]
    (F C : Finset V) (row : I → Finset V) (removed : I → V)
    (hinj : Function.Injective row)
    (hrem : ∀ i, removed i ∈ C ∧ row i = C.erase (removed i))
    (hr : ∀ i, (row i \ F).card = 1) (hc : (C \ F).card = 2) :
    Fintype.card I ≤ 2 := by
  let f : I → ↥(C \ F) := fun i => ⟨removed i,
    removed_vertex_external F C (row i) (removed i) (hrem i).1 (hrem i).2 (hr i) hc⟩
  have hf : Function.Injective f := by
    intro i j h
    apply hinj
    have he : removed i = removed j := congrArg Subtype.val h
    rw [(hrem i).2, (hrem j).2, he]
  simpa [hc] using Fintype.card_le_of_injective f hf

theorem cubic_label_six (n a c s : ℕ)
    (hn : n ≤ 12) (hs : 0 < s) (hsize : n = a+s+c)
    (ha : 2*s ≤ a) (hc : 2*s ≤ c)
    (hpairA : 6*(a-s) ≤ a*(a-1))
    (hpairC : 6*(c-s) ≤ c*(c-1)) : s = 2 := by
  have hcases : s = 1 ∨ s = 2 := by omega
  rcases hcases with rfl | h
  · have ha6 : 6 ≤ a := by
      by_contra h
      have ha5 : a ≤ 5 := by omega
      interval_cases a <;> norm_num at *
    have hc6 : 6 ≤ c := by
      by_contra h
      have hc5 : c ≤ 5 := by omega
      interval_cases c <;> norm_num at *
    omega
  · exact h

theorem cubic_component_size (n labels : ℕ)
    (hmin : 10 ≤ n) (hmax : n ≤ 12) (hedges : 3*n = 6*labels) :
    (n = 10 ∧ labels = 5) ∨ (n = 12 ∧ labels = 6) := by omega

theorem two_cofactor_bound (d u v : ℤ)
    (h : d = u+v) (hu : |u| ≤ 8) (hv : |v| ≤ 8) : |d| ≤ 16 := by
  have hu' := abs_le.mp hu
  have hv' := abs_le.mp hv
  apply abs_le.mpr
  constructor <;> omega

theorem thirteen_disjoint_support_profile (b t n : ℕ)
    (hn : n ≤ 13) (hb : 5 ≤ b) (ht : 8 ≤ t) (hd : b+t ≤ n) :
    n = 13 ∧ b = 5 ∧ t = 8 ∧ b+t = n := by omega

#print axioms tight_neighborhood
#print axioms removed_vertex_external
#print axioms two_external_ridges_bound
#print axioms cubic_label_six
#print axioms cubic_component_size
#print axioms two_cofactor_bound
#print axioms thirteen_disjoint_support_profile
end MO364725.Resume.RankTwelve
