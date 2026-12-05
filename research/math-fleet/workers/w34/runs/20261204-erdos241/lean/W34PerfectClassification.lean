import W34OddPerfectGap
import W34FourPerfectGap
import W34PairPerfectGap

/-! # Noncoverage of signed triples for every finite B3 set of size at least four -/

namespace W34PerfectClassification

open W34GroupSigned W34SignedTransform W34TwoLabelConstraint W34HallProduct

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem signedSupport_ne_univ_of_twice_odd {A : Finset G} (hB3 : IsB3 A)
    {b : ℕ} (hm : A.card=2*b) (hodd : Odd b) (hlarge : 3≤b) :
    signedSupport A ≠ Finset.univ := by
  classical
  intro hS
  obtain ⟨d,hd⟩ := hodd
  let v := b*(8*d+2)+2
  have hc : b.Coprime v := by
    dsimp [v]
    simpa only [Nat.coprime_mul_left_add_right,Nat.coprime_mul_right_add_right]
      using (show Odd b from ⟨d,hd⟩).coprime_two_right
  have hord : Fintype.card G=b*v := by
    have h := perfect_order_identity hB3 hS
    have hm' : (A.card:ℝ)=2*(b:ℝ) := by exact_mod_cast hm
    have hd' : (b:ℝ)=2*(d:ℝ)+1 := by exact_mod_cast hd
    have he : (Fintype.card G:ℝ)=(b:ℝ)*((b:ℝ)*(8*(d:ℝ)+2)+2) := by
      rw [hm',hd'] at h
      rw [hd']
      nlinarith only [h]
    exact_mod_cast he
  let _ : Fintype (torsion G b) := Fintype.ofFinite _
  let _ : Fintype (torsion G v) := Fintype.ofFinite _
  have hsize : Fintype.card (torsion G b)=b := by
    simpa only [Nat.card_eq_fintype_card] using (factor_cards G hc hord).1
  obtain ⟨x,y,hxy,_,hB,hP⟩ := W34HallPairGraph.pair_graph_form_of_coprime_order hB3 hS
    hc hord (show ¬2∣b by omega) (show b*2=A.card by omega)
  apply W34PairPerfectGap.signedSupport_ne_univ x y hxy hB _ _ hP
  · rw [hsize]
    exact ⟨d,hd⟩
  · rwa [hsize]

theorem signedSupport_ne_univ {A : Finset G} (hB3 : IsB3 A) (hm : 4≤A.card) :
    signedSupport A ≠ Finset.univ := by
  by_cases ho : Odd A.card
  · apply W34OddPerfectGap.signedSupport_ne_univ_of_odd hB3 ho
    obtain ⟨k,hk⟩ := ho
    omega
  by_cases h4 : 4∣A.card
  · exact W34FourPerfectGap.signedSupport_ne_univ_of_four_dvd hB3 h4
  obtain ⟨b,hb⟩ := (Nat.even_or_odd A.card).resolve_right ho
  have hb' : Odd b := ⟨b/2,by omega⟩
  apply signedSupport_ne_univ_of_twice_odd hB3 (show A.card=2*b by omega) hb'
  obtain ⟨k,hk⟩ := hb'
  omega

theorem exists_signed_hole {A : Finset G} (hB3 : IsB3 A) (hm : 4≤A.card) :
    ∃ g : G, g ∉ signedSupport A := by
  classical
  by_contra! h
  exact signedSupport_ne_univ hB3 hm (Finset.eq_univ_of_forall h)

end W34PerfectClassification
