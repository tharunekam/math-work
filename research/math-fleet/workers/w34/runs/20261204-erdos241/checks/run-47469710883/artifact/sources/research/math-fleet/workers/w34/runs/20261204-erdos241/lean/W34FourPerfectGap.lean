import W34FourHallGraph
import W34OddTargetGap

/-! # Signed noncoverage for B3 sets with cardinality divisible by four -/

namespace W34FourPerfectGap

open W34GroupSigned W34SignedTransform W34HallProduct

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem factor_order {A : Finset G} (hB3 : IsB3 A) (hS : signedSupport A=Finset.univ)
    {k : ℕ} (hk : A.card=4*(k+1)) :
    Fintype.card G=A.card*(2*(k+1)*(4*k+3)+1) := by
  have h := perfect_order_identity hB3 hS
  have he : (A.card:ℝ)=4*((k:ℝ)+1) := by exact_mod_cast hk
  have hf : (Fintype.card G:ℝ)=(A.card:ℝ)*(2*((k:ℝ)+1)*(4*(k:ℝ)+3)+1) := by
    rw [he] at h ⊢
    nlinarith only [h]
  exact_mod_cast hf

theorem signedSupport_ne_univ_of_four_dvd {A : Finset G} (hB3 : IsB3 A) (h4 : 4 ∣ A.card) :
    signedSupport A ≠ Finset.univ := by
  classical
  intro hS
  obtain ⟨n,hn⟩ := h4
  cases n with
  | zero =>
    have h := perfect_order_identity hB3 hS
    rw [hn] at h
    norm_num at h
    exact Fintype.card_ne_zero (by exact_mod_cast h)
  | succ k =>
    let v := 2*(k+1)*(4*k+3)+1
    have hk : A.card=4*(k+1) := hn
    have hord : Fintype.card G=A.card*v := factor_order hB3 hS hk
    have hodd : Odd v := ⟨(k+1)*(4*k+3),by dsimp [v]; ring⟩
    have hb : (2*(k+1)).Coprime v := by
      dsimp [v]
      simp only [Nat.coprime_mul_left_add_right,Nat.coprime_mul_right_add_right,Nat.coprime_one_right]
    have hc : A.card.Coprime v := by
      rw [show A.card=2*(2*(k+1)) by rw [hk]; ring]
      exact hodd.coprime_two_left.mul_left hb
    letI : Fintype (torsion G A.card) := Fintype.ofFinite _
    letI : Fintype (torsion G v) := Fintype.ofFinite _
    have hcards := factor_cards G hc hord
    simp only [Nat.card_eq_fintype_card] at hcards
    obtain ⟨f,_,hB,hP⟩ := W34FourHallGraph.graph_form_of_four_dvd hB3 hS hc hord
      (show 4∣A.card from ⟨k+1,hk⟩) rfl
    apply W34OddTargetGap.signedSupport_ne_univ_of_odd_target hB _ _ hP
    · rwa [hcards.2]
    · rw [hcards.1,hk]
      omega

end W34FourPerfectGap
