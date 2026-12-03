import ActivePartitions
import RootSplit
import CoreResult

namespace MO121687.FiniteGrid
open MO121687.Full

theorem component_of_license {n k g s : ℕ} {r : Record} (hs : s<n)
    (hk : k=n-s) (hb : 2*k-2≤n) (hg : 0<g) (hgn : g≤n)
    (hl : License n k g r) (hc : CoreResult r) :
    ComponentCertificate (n-g) g 0 s (2*k-2) := by
  obtain ⟨hgroup,hH,hW,ha,hc',hlu,hlv,hhu,hhv,hR⟩ := hl
  subst g
  have hs' : n-k=s := by omega
  rw [hs'] at hhu hR
  exact cert_of_core_result hs.le hb hg hgn hH hW ha hc' (by simpa only [hk] using hlu)
    hlv hhu hhv hR hc

/-- The remaining finite-grid child follows from only its licensed record
cores. Dimensions at and above moderateStart are excluded by its hypotheses. -/
theorem finiteMiddle_of_active
    (rows : ∀ g, 2≤g → g<40 → ∀ j<29, activeChunk g j=true)
    (cores : ∀ g i, i<(recordsFor g).size → Active g i → CoreResult (recordAt g i)) :
    FiniteMiddleGrids := by
  intro e g n s hn hn' he hcut hg hg' hs hq hdense hnot
  have hbefore : n<moderateStart g := by
    by_contra! h
    by_cases h15 : 15≤g
    · obtain ⟨h40,H⟩ := moderate_above h15 hg' h
      exact (Nat.not_lt_of_ge H) (hnot h15 h40)
    · have hc : moderateStart g=229 := by interval_cases g <;> rfl
      omega
  let k := n-s
  have hbase : n*baseline n s+singletons n s=baseSlots n s := Nat.div_add_mod _ _
  rw [hq,mul_zero,zero_add] at hbase
  have hbound : singletons n s<n := Nat.mod_lt _ (by omega)
  have hb : singletons n s=2*k-2 := by dsimp [baseSlots,k] at hbase ⊢; omega
  have hcut' : n<40 → 2≤n-g := fun h => by have := hcut h; omega
  have H := dimension_bounds n g s hn hn' hg hg' (by omega) hcut' hs
    (show 2*(n-1-s)<n by change baseSlots n s<n; rwa [←hbase]) hdense
  have hhi : n≤activeHigh g k := le_min H.2.2.2 (by omega)
  have hr := row_of_chunks H.2.1 (rows g hg hg')
  obtain ⟨i,hi,ha,hlic⟩ := selected_of_row hr H.2.2.1 hhi
  rw [show e=n-g by omega,hb]
  exact component_of_license hs rfl (by omega) (by omega) (by omega) hlic (cores g i hi ha)

#print axioms finiteMiddle_of_active
end MO121687.FiniteGrid
