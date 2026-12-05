import W34OddGraphGap
import W34HallTransport

/-! # Every finite abelian B3 set of odd size at least five misses a signed sum -/

namespace W34OddPerfectGap

open W34GroupSigned W34SignedTransform W34HallProduct

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem factor_order {A : Finset G} (hB3 : IsB3 A) (hS : signedSupport A=Finset.univ)
    {k : ℕ} (hk : A.card = 2*k+1) :
    Fintype.card G=A.card*(A.card*k+1) := by
  have h := perfect_order_identity hB3 hS
  have he : (A.card:ℝ)=2*(k:ℝ)+1 := by exact_mod_cast hk
  have heq : (Fintype.card G:ℝ)=(A.card:ℝ)*((A.card:ℝ)*(k:ℝ)+1) := by
    rw [he] at h ⊢
    nlinarith only [h]
  exact_mod_cast heq

theorem signedSupport_ne_univ_of_odd {A : Finset G} (hB3 : IsB3 A)
    (hodd : Odd A.card) (hm : 5 ≤ A.card) : signedSupport A ≠ Finset.univ := by
  classical
  intro hS
  obtain ⟨k,hk⟩ := hodd
  let v := A.card*k+1
  have hord : Fintype.card G = A.card*v := factor_order hB3 hS hk
  have hc : A.card.Coprime v := by
    dsimp [v]
    simp only [Nat.coprime_mul_left_add_right,Nat.coprime_mul_right_add_right,Nat.coprime_one_right]
  letI : Fintype (torsion G A.card) := Fintype.ofFinite _
  letI : Fintype (torsion G v) := Fintype.ofFinite _
  have hsize : Fintype.card (torsion G A.card)=A.card := by
    simpa only [Nat.card_eq_fintype_card] using (factor_cards G hc hord).1
  obtain ⟨f,_,hB,hP⟩ := W34HallTransport.graph_form_of_coprime_order hB3 hS hc hord
    (show ¬ 2 ∣ A.card by omega) rfl
  apply W34OddGraphGap.signedSupport_ne_univ_of_odd_graph hB _ _ hP
  · rw [hsize]
    exact ⟨k,hk⟩
  · rwa [hsize]

end W34OddPerfectGap
