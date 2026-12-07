import TorsionRowsPhysical

namespace Erdos132.TorsionRepresentatives

open OddGridAxis PhysicalOddSpokes TorsionRowsPhysical
open scoped ComplexConjugate Classical

theorem related_refl (q : ℕ) (p : ℂ) : related q p p :=
  ⟨1,one_pow q,Or.inl (one_mul p).symm⟩

theorem related_symm {q : ℕ} (pos : 0<q) {p v : ℂ} (h : related q p v) :
    related q v p := by
  obtain ⟨z,zq,hz⟩ := h
  have zn := nonzero_of_unit (unit_of_root pos.ne' zq)
  rcases hz with h|h
  · refine ⟨z⁻¹,by rw [inv_pow,zq,inv_one],Or.inl ?_⟩
    rw [h,←mul_assoc,inv_mul_cancel₀ zn,one_mul]
  · refine ⟨(conj z)⁻¹,?_,Or.inr ?_⟩
    · rw [inv_pow,←map_pow,zq,map_one,inv_one]
    · have cn : conj z≠0 := fun eq => zn ((starRingEnd ℂ).injective (eq.trans (map_zero _).symm))
      rw [h,map_mul,Complex.conj_conj,←mul_assoc,inv_mul_cancel₀ cn,one_mul]

theorem seeded {α : Type*} [DecidableEq α] (R : α→α→Prop) (refl : ∀x,R x x)
    (symm : ∀{x y},R x y → R y x) (b : α) (S : Finset α) :
    ∃G : Finset α,b∈G ∧ G⊆insert b S ∧
    (∀p∈G,∀v∈G,p≠v → ¬R p v) ∧ (∀x∈insert b S,∃p∈G,R p x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨{b},by simp,by simp,?_,?_⟩
    · intro p hp v hv diff
      exact (diff ((Finset.mem_singleton.mp hp).trans (Finset.mem_singleton.mp hv).symm)).elim
    · intro x hx
      have eq : x=b := by simpa using hx
      exact ⟨b,Finset.mem_singleton_self _,by simpa only [eq] using refl b⟩
  | @insert x T _ ih =>
    obtain ⟨G,bG,sub,apart,cover⟩ := ih
    have liftSub : G⊆insert b (insert x T) := by
      intro p hp
      rcases Finset.mem_insert.mp (sub hp) with e|t
      · exact Finset.mem_insert.mpr (Or.inl e)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem t)
    by_cases old : ∃p∈G,R p x
    · refine ⟨G,bG,liftSub,apart,?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with h|h
      · exact cover y (Finset.mem_insert.mpr (Or.inl h))
      · rcases Finset.mem_insert.mp h with e|t
        · simpa only [e] using old
        · exact cover y (Finset.mem_insert_of_mem t)
    · refine ⟨insert x G,Finset.mem_insert_of_mem bG,?_,?_,?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl|g
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact liftSub g
      · intro p hp v hv diff rel
        rcases Finset.mem_insert.mp hp with rfl|pg <;> rcases Finset.mem_insert.mp hv with rfl|vg
        · exact diff rfl
        · exact old ⟨v,vg,symm rel⟩
        · exact old ⟨p,pg,rel⟩
        · exact apart p pg v vg diff rel
      · intro y hy
        by_cases eq : y=x
        · exact ⟨x,Finset.mem_insert_self _ _,by simpa only [eq] using refl x⟩
        · have ht : y∈insert b T := by
            rcases Finset.mem_insert.mp hy with h|h
            · exact Finset.mem_insert.mpr (Or.inl h)
            · exact Finset.mem_insert_of_mem ((Finset.mem_insert.mp h).resolve_left eq)
          obtain ⟨p,hp,hit⟩ := cover y ht
          exact ⟨p,Finset.mem_insert_of_mem hp,hit⟩

theorem physical {q : ℕ} (pos : 0<q) (A : Finset ℂ) {b : ℂ} (hb : b∈A) (bn : b≠0) :
    ∃G : Finset ℂ,b∈G ∧ G⊆A ∧ (∀p∈G,p≠0) ∧
    (∀p∈G,∀v∈G,p≠v → ¬related q p v) ∧
    (∀x∈A,x≠0 → ∃p∈G,related q p x) := by
  classical
  obtain ⟨G,bG,sub,apart,cover⟩ :=
    seeded (related q) (related_refl q) (fun h => related_symm pos h) b (A.erase 0)
  have bs : b∈A.erase 0 := Finset.mem_erase.mpr ⟨bn,hb⟩
  rw [Finset.insert_eq_of_mem bs] at sub cover
  exact ⟨G,bG,fun _ hp => Finset.mem_of_mem_erase (sub hp),fun _ hp => (Finset.mem_erase.mp (sub hp)).1,
    apart,fun x hx hn => cover x (Finset.mem_erase.mpr ⟨hn,hx⟩)⟩

#print axioms related_refl
#print axioms related_symm
#print axioms seeded
#print axioms physical

end Erdos132.TorsionRepresentatives