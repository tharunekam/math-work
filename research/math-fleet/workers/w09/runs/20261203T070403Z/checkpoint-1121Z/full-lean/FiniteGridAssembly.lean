import FiniteGridSegments
import CoreResult
import RemainingCases
import SmallFour

namespace MO121687.FiniteGrid
open MO121687.Full

theorem certificate_of_license {n k g s : ℕ} {r : Record} (hs : s<n)
    (hk : k=n-s) (hb : 2*k-2≤n) (hg : 0<g) (hgn : g≤n)
    (hl : License n k g r) (hc : CoreResult r) :
    ComponentCertificate (n-g) g 0 s (2*k-2) := by
  obtain ⟨hgroup,hH,hW,ha,hc',hlu,hlv,hhu,hhv,hR⟩ := hl
  subst g
  have hs' : n-k=s := by omega
  rw [hs'] at hhu hR
  exact cert_of_core_result hs.le hb hg hgn hH hW ha hc' (by simpa only [hk] using hlu)
    hlv hhu hhv hR hc

theorem finite_cert_of_groupOK (n e g s : ℕ) (hn : 5≤n) (hn' : n≤228) (he : e+g=n)
    (hcut : n<40 → 2≤e) (hg : 2≤g) (hg' : g<40) (hs : s<n) (hq : baseline n s=0)
    (hdense : 34*(s-1)<31*(n-1)) (hgroup : groupOK g=true)
    (hcores : ∀ i, i<(recordsFor g).size → CoreResult (recordAt g i)) :
    ComponentCertificate e g 0 s (singletons n s) := by
  let k := n-s
  have hbase : n*baseline n s+singletons n s=baseSlots n s := Nat.div_add_mod _ _
  rw [hq,mul_zero,zero_add] at hbase
  have hbound : singletons n s<n := Nat.mod_lt _ (by omega)
  have hb : singletons n s=2*k-2 := by dsimp [baseSlots,k] at hbase ⊢; omega
  have hcut' : n<40 → 2≤n-g := fun h => by have := hcut h; omega
  have H := dimension_bounds n g s hn hn' hg hg' (by omega) hcut' hs
    (show 2*(n-1-s)<n by change baseSlots n s<n; rwa [←hbase]) hdense
  have hseg := List.all_eq_true.mp hgroup k (List.mem_range.mpr H.2.1)
  obtain ⟨i,hi,hlic⟩ := selected_of_check g k (upperDim k) (segments g k) (lowerDim g k) n
    hseg H.2.2.1 H.2.2.2
  rw [show e=n-g by omega,hb]
  exact certificate_of_license hs rfl (by omega) (by omega) (by omega) hlic (hcores i hi)

private theorem endpoint_three_four : Endpoint 4 := by
  let f (i : Fin 4) : Poly (Fin 3) := if i=0 then MvPolynomial.X 0 else
    if i=1 then MvPolynomial.X 1 else if i=2 then MvPolynomial.X 2 else 0
  have hf (i : Fin 4) : Positive (f i) := by
    dsimp [f]
    split
    · exact Positive.var _
    · split
      · exact Positive.var _
      · split
        · exact Positive.var _
        · exact Positive.zero
  have H := four_endpoint.subst f hf
  have he : fourList.map (MvPolynomial.aeval f)=shape3 4 (MvPolynomial.X (0:Fin 3))
      (MvPolynomial.X (1:Fin 3)) (MvPolynomial.X (2:Fin 3)) := by
    simp [fourList,shape3,f,List.replicate_succ,
      show (1:Fin 4)≠0 by decide,show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,
      show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide]
  rw [mixture_subst,he,map_pow,map_mul,MvPolynomial.aeval_C,map_list_sum,he] at H
  exact H

def GenericMiddle : Prop :=
  ∀ n s g, 229≤n → s≤n-1 → n≤2*s+1 → 34*(s-1)<31*(n-1) → 2≤g → g<40 →
    ComponentCertificate (n-g) g 0 s (2*n-2-2*s)

/-- The only unbounded numerical premise is the 38 generic fixed top-group
references. All remaining premises are finite data or endpoint inequalities. -/
theorem root_from_reference_data
    (ends : ∀ n, 5≤n → n<40 → Endpoint n)
    (coverage : ∀ g, 2≤g → g<40 → groupOK g=true)
    (cores : ∀ g i, i<(recordsFor g).size → CoreResult (recordAt g i))
    (generic : GenericMiddle) :
    OMA.R_mo_121687_R1.RootStatement := by
  apply root_from_remaining four_endpoint
  · intro n hn hn'
    by_cases hf : n=4
    · subst n; exact endpoint_three_four
    · exact ends n (by omega) hn'
  · intro e g n s hn he hcut hg hsmall hs hq hd
    by_cases hfinite : n≤228
    · exact finite_cert_of_groupOK n e g s hn hfinite he hcut hg hsmall hs hq hd
        (coverage g hg hsmall) (cores g)
    · have hbase : n*baseline n s+singletons n s=baseSlots n s := Nat.div_add_mod _ _
      rw [hq,mul_zero,zero_add] at hbase
      dsimp [baseSlots] at hbase
      have hbound : singletons n s<n := Nat.mod_lt _ (by omega)
      rw [show e=n-g by omega,show singletons n s=2*n-2-2*s by omega]
      exact generic n s g (by omega) (by omega) (by omega) hd hg hsmall

#print axioms finite_cert_of_groupOK
#print axioms root_from_reference_data
end MO121687.FiniteGrid
