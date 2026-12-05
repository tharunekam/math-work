import XorClassification
import FamilySpec

namespace EricksonFamily

open EricksonXorArithmetic

theorem spec_classification (k : Nat) : (∃ n, Spec n k) ↔ k ∉ bad :=
  classification k

theorem spec_order {n k : Nat} (h : Spec n k) (positive : 4 ≤ k) :
    0<n ∧ n≤2*k := by
  obtain ⟨a,b,e,d,cap,total⟩ := h
  constructor
  · by_cases zero : n=0
    · subst n
      simp at total
      omega
    · omega
  · by_cases big : 9≤n
    · have scaled := Nat.mul_le_mul_left n (show 8≤n-1 by omega)
      rw [Nat.mul_comm n 8] at scaled
      omega
    · omega

/-- For either marker count, the full palette is attainable whereas no
induced selection having its corresponding exceptional count satisfies Spec. -/
theorem available_shifts {c m : Nat} (large : 208≤c) (hm : m∈forbidden) :
    ∃ (h n : Nat), (h=1 ∨ h=2) ∧ 0<n ∧ n≤2*c ∧ Spec n (c-h) ∧
      ∀ q : Nat, ¬Spec q (m-h) := by
  obtain ⟨j,hj,h1 | h2⟩ := (shifted_iff m).mp hm
  · obtain ⟨n,hn⟩ : ∃ n, Spec n (c-1) := from_206 _ (by omega)
    have order := spec_order hn (by omega)
    refine ⟨1,n,Or.inl rfl,order.1,by omega,hn,?_⟩
    intro q sq
    have sq2 : Spec q j := by simpa only [h1,Nat.add_sub_cancel] using sq
    exact (spec_classification j).mp ⟨q,sq2⟩ hj
  · obtain ⟨n,hn⟩ : ∃ n, Spec n (c-2) := from_206 _ (by omega)
    have order := spec_order hn (by omega)
    refine ⟨2,n,Or.inr rfl,order.1,by omega,hn,?_⟩
    intro q sq
    have eq : m-2=j := by omega
    have sq2 : Spec q j := by simpa only [eq] using sq
    exact (spec_classification j).mp ⟨q,sq2⟩ hj

end EricksonFamily
