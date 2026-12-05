import W34RegionalMass
import W34Affine

/-! # Signed triples in one congruence class of an integer window -/

namespace W34SignedResidueWindow

open W34B3 W34RegionalMass

def intLabels (A : Finset ℕ) : Finset ℤ := A.image (fun a : ℕ => (a:ℤ))

theorem lift_int_labels {A : Finset ℕ} (v : Multiset ℤ)
    (hv : ∀ t ∈ v, t ∈ intLabels A) :
    ∃ w : Multiset ℕ, (∀ a ∈ w, a ∈ A) ∧ w.map (fun a : ℕ => (a:ℤ))=v := by
  induction v using Multiset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | cons t v ih =>
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp (hv t (Multiset.mem_cons_self _ _))
    obtain ⟨w,hw,hmap⟩ := ih (fun z hz => hv z (Multiset.mem_cons_of_mem hz))
    exact ⟨a ::ₘ w,Multiset.forall_mem_cons.mpr ⟨ha,hw⟩,by simp only [Multiset.map_cons,he,hmap]⟩

theorem sum_int_map (v : Multiset ℕ) :
    (v.map (fun a : ℕ => (a:ℤ))).sum=(v.sum:ℤ) := by
  induction v using Multiset.induction_on with
  | empty => simp
  | cons a v ih => simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add, ih]

theorem intLabels_B3 {A : Finset ℕ} (hb : IsBh A 3) :
    W34GroupSigned.IsB3 (intLabels A) := by
  intro v w hv hw hvA hwA he
  obtain ⟨v',hV,hv'⟩ := lift_int_labels v hvA
  obtain ⟨w',hW,hw'⟩ := lift_int_labels w hwA
  have hcv : v'.card=3 := by simpa only [← hv',Multiset.card_map] using hv
  have hcw : w'.card=3 := by simpa only [← hw',Multiset.card_map] using hw
  rw [← hv',← hw',sum_int_map,sum_int_map] at he
  have hs : v'.sum=w'.sum := by exact_mod_cast he
  exact hv'.symm.trans ((congrArg (Multiset.map (fun a : ℕ => (a:ℤ)))
    (hb v' w' hcv hcw hV hW hs)).trans hw')

noncomputable def window (L U q r : ℤ) : Finset ℤ :=
  (Finset.Icc L U).filter (fun t => t%q=r%q)

theorem card_window {L U q r : ℤ} (hLU : L≤U) (hq : 0<q) :
    ((window L U q r).card:ℤ) ≤ U/q+1-L/q := by
  let S := window L U q r
  have hinj : Set.InjOn (fun t : ℤ => t/q) (↑S) := by
    intro s hs t ht he
    exact Int.ext_ediv_emod he ((Finset.mem_filter.mp hs).2.trans (Finset.mem_filter.mp ht).2.symm)
  have hsub : S.image (fun t : ℤ => t/q) ⊆ Finset.Icc (L/q) (U/q) := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hL,hU⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
    exact Finset.mem_Icc.mpr ⟨Int.ediv_le_ediv hq hL,Int.ediv_le_ediv hq hU⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hc
  have hle := Int.ediv_le_ediv hq hLU
  have hc' : (S.card:ℤ) ≤ ((Finset.Icc (L/q) (U/q)).card:ℤ) := by exact_mod_cast hc
  simpa only [Int.card_Icc_of_le _ _ (by omega : L/q≤U/q+1)] using hc'

theorem signed_class_cap {A : Finset ℕ} (hb : IsBh A 3) {L U q r : ℤ}
    (hLU : L≤U) (hq : 0<q) :
    (∑ x ∈ window L U q r, ((W34GroupSigned.tripleFiber (intLabels A) x).card:ℤ)) ≤
      2*(U/q+1-L/q)+2*(A.card:ℤ)^2 := by
  let S := window L U q r
  have he := (abs_le.mp (signed_mass_region_error (intLabels_B3 hb) S)).2
  have hc : (intLabels A).card=A.card := Finset.card_image_of_injective _ Int.ofNat_injective
  have hi : ((S ∩ W34GroupSigned.signedSupport (intLabels A)).card:ℤ) ≤ (S.card:ℤ) := by
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_left :
      S ∩ W34GroupSigned.signedSupport (intLabels A) ⊆ S)
  rw [hc] at he
  have hw : (S.card:ℤ)≤U/q+1-L/q := card_window hLU hq
  change (∑ x ∈ S, ((W34GroupSigned.tripleFiber (intLabels A) x).card:ℤ)) ≤ _
  linarith only [he,hi,hw]

end W34SignedResidueWindow
