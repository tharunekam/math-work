import VegaDonors
import E128Session82f0.QFull.D1Certificate
/-!
Exact asymmetric donor proof generated from an independently replayed rational
certificate. The finite graph, donor maps and proof pattern retain W9061604,
W160, W17, @AmfixXx and @sanchan's original attribution. New interval extension
and translation: session sess-20261211-2255-82f0. No ordering or symmetry premise.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace E128Session82f0.QFull

open W9061604VegaDonors
open scoped BigOperators
/-- The extra domain hypothesis is explicit: SparseOn itself has bound 2/5. -/
def independentBound (a : ℝ) (w : X → ℝ) : Prop :=
  ∀ s : X → Bool, (∀ i j, s i = true → s j = true → ¬ donorRel true i j) →
    (∑ i, if s i then w i else 0) ≤ a
def alternateHeavyDomain (w : X → ℝ) : Prop :=
  ImageRegion (3 : Fin 4) w ∧ independentBound alpha w
private def pick (w : X → ℝ) : W := fun i => w i.succ
private def insert (t : W) (j : X) : ℝ := match j.val with
  | 0 => 0
  | 1 => t 0
  | 2 => t 1
  | 3 => t 2
  | 4 => t 3
  | 5 => t 4
  | 6 => t 5
  | 7 => t 6
  | 8 => t 7
  | 9 => t 8
  | 10 => t 9
  | 11 => t 10
  | 12 => t 11
  | _ => t 12
private def iset (r : Fin 20) (j : X) : Bool :=
  ((#[1038, 1052, 1336, 2360, 2416, 2528, 4544, 4614, 4738, 4800, 5126, 5376, 8206, 8220, 8710, 8834, 10296, 10352, 10464, 10944] : Array Nat)[r.val]!).testBit j.val
private theorem iset_independent : ∀ (r : Fin 20) (i j : X),
    iset r i = true → iset r j = true → ¬ donorRel true i j := by decide +kernel
private def indmass (r : Fin 20) (w : W) : ℝ := match r.val with
  | 0 => ((w 0 + w 1) + (w 2 + w 9))
  | 1 => ((w 1 + w 2) + (w 3 + w 9))
  | 2 => ((w 2 + w 3) + (w 4 + (w 7 + w 9)))
  | 3 => ((w 2 + w 3) + (w 4 + (w 7 + w 10)))
  | 4 => ((w 3 + w 4) + (w 5 + (w 7 + w 10)))
  | 5 => ((w 4 + w 5) + (w 6 + (w 7 + w 10)))
  | 6 => ((w 5 + w 6) + (w 7 + w 11))
  | 7 => ((w 0 + w 1) + (w 8 + w 11))
  | 8 => ((w 0 + w 6) + (w 8 + w 11))
  | 9 => ((w 5 + w 6) + (w 8 + w 11))
  | 10 => ((w 0 + w 1) + (w 9 + w 11))
  | 11 => (w 7 + (w 9 + w 11))
  | 12 => ((w 0 + w 1) + (w 2 + w 12))
  | 13 => ((w 1 + w 2) + (w 3 + w 12))
  | 14 => ((w 0 + w 1) + (w 8 + w 12))
  | 15 => ((w 0 + w 6) + (w 8 + w 12))
  | 16 => ((w 2 + w 3) + (w 4 + (w 10 + w 12)))
  | 17 => ((w 3 + w 4) + (w 5 + (w 10 + w 12)))
  | 18 => ((w 4 + w 5) + (w 6 + (w 10 + w 12)))
  | _ => ((w 5 + w 6) + (w 8 + (w 10 + w 12)))
private theorem indmass_eq (r : Fin 20) (w : X → ℝ) :
    (∑ j, if iset r j then w j else 0) = indmass r (pick w) := by
  fin_cases r <;> norm_num [Fin.sum_univ_succ, Fin.succ, iset, indmass, pick, Nat.testBit_eq_decide_div_mod_eq] <;> ring
private def origHeavy (j : X) : Bool := (766 : Nat).testBit j.val
private theorem seleq : ∀ j : X, selected (3 : Fin 4) j = origHeavy j := by decide +kernel
private theorem heavy_mass (w : X → ℝ) : (∑ j, if selected (3 : Fin 4) j then w j else 0) = (((w 1 + w 2) + (w 3 + w 4)) + ((w 5 + w 6) + (w 7 + w 9))) := by
  simp_rw [seleq]
  norm_num [Fin.sum_univ_succ, Fin.succ, origHeavy, Nat.testBit_eq_decide_div_mod_eq] ; ring1!
private theorem mass_pick (w : X → ℝ) (hn : (∑ j, w j) = 1)
    (hz : ∀ j : X, occupied (3 : Fin 4) j = false → w j = 0) : mass (pick w) = 1 := by
  have z0 : w 0 = 0 := hz _ (by decide +kernel)
  have h : (∑ j, w j) = w 0 + mass (pick w) := by
    norm_num [Fin.sum_univ_succ, Fin.succ, mass, pick] ; ring
  linarith only [hn, z0, h]
private theorem mass_insert (t : W) : (∑ j, insert t j) = mass t := by
  norm_num [Fin.sum_univ_succ, Fin.succ, insert, mass] ; ring
private theorem cap_insert (w : X → ℝ) (hw : ∀ j, 0 ≤ w j) (t : W)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ pick w i) : ∀ j, 0 ≤ insert t j ∧ insert t j ≤ w j := by
  intro j
  fin_cases j
  · exact ⟨le_rfl, hw _⟩
  · exact ht 0
  · exact ht 1
  · exact ht 2
  · exact ht 3
  · exact ht 4
  · exact ht 5
  · exact ht 6
  · exact ht 7
  · exact ht 8
  · exact ht 9
  · exact ht 10
  · exact ht 11
  · exact ht 12
private def adjB (i j : X) : Bool :=
  ((#[2360, 2416, 2528, 4801, 4739, 4615, 1038, 1052, 8711, 1336, 10944, 5127, 10296, 5376] : Array Nat)[i.val]!).testBit j.val
private theorem adj_iff : ∀ i j : X, donorRel true i j ↔ adjB i j = true := by decide +kernel
private theorem energy14 (t : X → ℝ) : W160Interpolation.edge (donorRel true) t t =
    2 * (((((t 0 * t 3 + t 0 * t 4) + (t 0 * t 5 + t 0 * t 8)) + ((t 0 * t 11 + t 1 * t 4) + (t 1 * t 5 + t 1 * t 6))) + (((t 1 * t 8 + t 1 * t 11) + (t 2 * t 5 + t 2 * t 6)) + ((t 2 * t 7 + t 2 * t 8) + (t 2 * t 11 + t 3 * t 6)))) + ((((t 3 * t 7 + t 3 * t 9) + (t 3 * t 12 + t 4 * t 7)) + ((t 4 * t 9 + t 4 * t 12) + (t 5 * t 9 + t 5 * t 12))) + (((t 6 * t 10 + t 7 * t 10) + (t 8 * t 9 + t 8 * t 13)) + ((t 9 * t 10 + t 10 * t 11) + (t 10 * t 13 + (t 11 * t 12 + t 12 * t 13)))))) := by
  unfold W160Interpolation.edge
  simp_rw [adj_iff]
  norm_num [Fin.sum_univ_succ, Fin.succ, adjB, Nat.testBit_eq_decide_div_mod_eq] ; ring1!
private theorem energy_insert (t : W) :
    W160Interpolation.edge (donorRel true) (insert t) (insert t) = energy t := by
  rw [energy14]
  norm_num [insert, energy] ; ring
/-- A new conditional donor interval. The unrestricted 2/5 obligation remains open. -/
theorem alternateHeavySparse : SparseOn true alternateHeavyDomain := by
  intro w hw hn _ dom
  have hm := mass_pick w hn dom.1.2
  have ip (r : Fin 20) : indmass r (pick w) ≤ alpha := by
    rw [← indmass_eq]
    exact dom.2 _ (iset_independent r)
  have h13 : 0 ≤ f0 (pick w) := by
    have hi := ip (0 : Fin 20)
    dsimp [indmass] at hi
    unfold f0
    rw [hm]
    norm_num [alpha] at hi ⊢
    linarith only [hi]
  have h14 : 0 ≤ f1 (pick w) := by
    have hi := ip (1 : Fin 20)
    dsimp [indmass] at hi
    unfold f1
    rw [hm]
    norm_num [alpha] at hi ⊢
    linarith only [hi]
  have h15 : 0 ≤ f2 (pick w) := by
    have hi := ip (2 : Fin 20)
    dsimp [indmass] at hi
    unfold f2
    rw [hm]
    norm_num [alpha] at hi ⊢
    linarith only [hi]
  have h16 : 0 ≤ f3 (pick w) := by
    have hi := ip (3 : Fin 20)
    dsimp [indmass] at hi
    unfold f3
    rw [hm]
    norm_num [alpha] at hi ⊢
    linarith only [hi]
  have h17 : 0 ≤ f4 (pick w) := by
    have hi := ip (4 : Fin 20)
    dsimp [indmass] at hi
    unfold f4
    rw [hm]
    norm_num [alpha] at hi ⊢
    linarith only [hi]
  have h18 : 0 ≤ f5 (pick w) := by
    have hi := ip (5 : Fin 20)
    dsimp [indmass] at hi
    unfold f5
    rw [hm]
    norm_num [alpha] at hi ⊢
    linarith only [hi]
  have h19 : 0 ≤ f6 (pick w) := by
    have hi := ip (6 : Fin 20)
    dsimp [indmass] at hi
    unfold f6
    rw [hm]
    norm_num [alpha] at hi ⊢
    linarith only [hi]
  have h20 : 0 ≤ f7 (pick w) := by
    have hi := ip (7 : Fin 20)
    dsimp [indmass] at hi
    unfold f7
    rw [hm]
    norm_num [alpha] at hi ⊢
    linarith only [hi]
  have h21 : 0 ≤ f8 (pick w) := by
    have hi := ip (8 : Fin 20)
    dsimp [indmass] at hi
    unfold f8
    rw [hm]
    norm_num [alpha] at hi ⊢
    linarith only [hi]
  have h22 : 0 ≤ f9 (pick w) := by
    have hi := ip (9 : Fin 20)
    dsimp [indmass] at hi
    unfold f9
    rw [hm]
    norm_num [alpha] at hi ⊢
    linarith only [hi]
  have h23 : 0 ≤ f10 (pick w) := by
    have hi := ip (10 : Fin 20)
    dsimp [indmass] at hi
    unfold f10
    rw [hm]
    norm_num [alpha] at hi ⊢
    linarith only [hi]
  have h24 : 0 ≤ f11 (pick w) := by
    have hi := ip (11 : Fin 20)
    dsimp [indmass] at hi
    unfold f11
    rw [hm]
    norm_num [alpha] at hi ⊢
    linarith only [hi]
  have h25 : 0 ≤ f12 (pick w) := by
    have hi := ip (12 : Fin 20)
    dsimp [indmass] at hi
    unfold f12
    rw [hm]
    norm_num [alpha] at hi ⊢
    linarith only [hi]
  have h26 : 0 ≤ f13 (pick w) := by
    have hi := ip (13 : Fin 20)
    dsimp [indmass] at hi
    unfold f13
    rw [hm]
    norm_num [alpha] at hi ⊢
    linarith only [hi]
  have h27 : 0 ≤ f14 (pick w) := by
    have hi := ip (14 : Fin 20)
    dsimp [indmass] at hi
    unfold f14
    rw [hm]
    norm_num [alpha] at hi ⊢
    linarith only [hi]
  have h28 : 0 ≤ f15 (pick w) := by
    have hi := ip (15 : Fin 20)
    dsimp [indmass] at hi
    unfold f15
    rw [hm]
    norm_num [alpha] at hi ⊢
    linarith only [hi]
  have h29 : 0 ≤ f16 (pick w) := by
    have hi := ip (16 : Fin 20)
    dsimp [indmass] at hi
    unfold f16
    rw [hm]
    norm_num [alpha] at hi ⊢
    linarith only [hi]
  have h30 : 0 ≤ f17 (pick w) := by
    have hi := ip (17 : Fin 20)
    dsimp [indmass] at hi
    unfold f17
    rw [hm]
    norm_num [alpha] at hi ⊢
    linarith only [hi]
  have h31 : 0 ≤ f18 (pick w) := by
    have hi := ip (18 : Fin 20)
    dsimp [indmass] at hi
    unfold f18
    rw [hm]
    norm_num [alpha] at hi ⊢
    linarith only [hi]
  have h32 : 0 ≤ f19 (pick w) := by
    have hi := ip (19 : Fin 20)
    dsimp [indmass] at hi
    unfold f19
    rw [hm]
    norm_num [alpha] at hi ⊢
    linarith only [hi]
  have h33 : 0 ≤ f20 (pick w) := by
    have hh : (1/2 : ℝ) < (((w 1 + w 2) + (w 3 + w 4)) + ((w 5 + w 6) + (w 7 + w 9))) := by
      simpa only [Heavy, heavy_mass] using dom.1.1
    unfold f20
    rw [hm]
    dsimp [pick]
    linarith only [hh]
  obtain ⟨t, ht, tm, te⟩ := certified_sparse (pick w) (fun i => hw _) h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33
  refine ⟨insert t, cap_insert w hw t ht, ?_, ?_⟩
  · rw [mass_insert, tm, hm]
  · rw [energy_insert]
    simpa [hm] using te
#print axioms alternateHeavySparse
end E128Session82f0.QFull
