import GhostRaceIntegrability
import GhostRaceRegularity
import GhostBoardStages

noncomputable section
open Set MeasureTheory
open scoped Classical BigOperators
namespace WastlundGhostStageIndependent
open WastlundGhostDeletion WastlundGhostSwitch WastlundGhostStatistic WastlundGhostMixed
open WastlundGhostFixedRace WastlundGhostRacePartition WastlundGhostRaceDecomposition
open WastlundGhostRaceIntegrability WastlundGhostBoardStages
open WastlundGhostBoardMatchingLimit WastlundGhostBoardFubini WastlundGhostBoardRegroup
open WastlundGhostCompetitor WastlundGhostActualWinner WastlundGhostRaceRegularity

def GroupLaw {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C] : Prop :=
  ∀ (k : ℕ) (b : C) (z : ℂ) (d : ℕ) (a : ℝ) (ha : 0 < a)
    (fit : k < Fintype.card R)
    (smallNonempty : (small (R:=R) k univ b).Nonempty)
    (largeNonempty : (family (R:=R) (k+1) (univ : Set C)).Nonempty)
    (integ : ∀ d,Integrable (price (family (R:=R) (k+1) (univ : Set C)) z d)
      (WastlundAdaptiveRace.boardLaw C a (fun _ : R => 1))),
    let F := small (R:=R) k univ b
    let H := family (R:=R) (k+1) (univ : Set C)
    let μ := WastlundAdaptiveRace.boardLaw C a (fun _ : R => 1)
    let B := ((Fintype.card R-k+d : ℕ):ℝ)
    (∫ v, incLevel F H z d v ∂μ) = (a/(B+a)) • ∫ v, mixture F H z d v ∂μ

def IntegratedLaw {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C] : Prop :=
  ∀ (k : ℕ) (b : C) (z : ℂ) (d : ℕ) (a : ℝ) (ha : 0 < a)
    (smallNonempty : (small (R:=R) k univ b).Nonempty)
    (largeNonempty : (family (R:=R) (k+1) (univ : Set C)).Nonempty)
    (integ : ∀ d,Integrable (price (family (R:=R) (k+1) (univ : Set C)) z d)
      (WastlundAdaptiveRace.boardLaw C a (fun _ : R => 1))),
    let F := small (R:=R) k univ b
    let H := family (R:=R) (k+1) (univ : Set C)
    let μ := WastlundAdaptiveRace.boardLaw C a (fun _ : R => 1)
    (∫ v,price H z (d+1) v ∂μ) = (∫ v,incLevel F H z d v ∂μ) +
      (∫ v,mixture F H z (d+1) v ∂μ) - ∫ v,incLevel F H z (d+1) v ∂μ

private theorem subtractChance (h s : ℝ) (hh : 0 < h) (hs : 0 < s) (x : ℂ) :
    x-(h/(s+h)) • x=(s/(s+h)) • x := by
  have he : 1-h/(s+h)=s/(s+h) := by field_simp [(add_pos hs hh).ne']; ring
  rw [← he, sub_smul,one_smul]

private theorem feasible {m c j : ℕ} (hm : j+1 ≤ m) (hc : j ≤ c) (b : Fin (c+1)) :
    (small (R:=Fin m) j univ b).Nonempty ∧
      (family (R:=Fin m) (j+1) (univ : Set (Fin (c+1)))).Nonempty := by
  let w (_ : Fin m) (_ : Fin (c+1)) : ℝ := 0
  obtain ⟨p,hp,_⟩ := deletedBase hm hc b w (fun _ _ => le_rfl)
  obtain ⟨s,hs,_⟩ := fullBase hm (Nat.succ_le_succ hc) w
  exact ⟨⟨p,⟨hp.1.1,hp.1.2.1,fun _ _ => mem_univ _⟩,hp.2⟩,
    ⟨s,hs.1,hs.2.1,fun _ _ => mem_univ _⟩⟩

/-- Exact finite positive-rate two-term physical recursion, before taking
the ghost-rate limit. It applies to every ghost count and every feasible
stage, including a square terminal. -/
theorem succ {m c j : ℕ} (groups : GroupLaw (R:=Fin m) (C:=Fin (c+1))) (balances : IntegratedLaw (R:=Fin m) (C:=Fin (c+1))) (hm : j+1 ≤ m) (hc : j ≤ c) (b : Fin (c+1)) (z : ℂ) (d : ℕ)
    (ht : max z.re 0 * ratio (j+1) m (c+1) < 1) {h : ℝ} (hh : 0 < h) :
    let F := small (R:=Fin m) j univ b
    let H := family (R:=Fin m) (j+1) (univ : Set (Fin (c+1)))
    let r := ((m-j+d : ℕ):ℝ)
    let s := ((m-j+d+1 : ℕ):ℝ)
    columnExpectation (recordedData H z (d+1)) h =
      (h/(r+h)) • columnExpectation (mixedData F H z d) h+
      (s/(s+h)) • columnExpectation (mixedData F H z (d+1)) h := by
  let F := small (R:=Fin m) j univ b
  let H := family (R:=Fin m) (j+1) (univ : Set (Fin (c+1)))
  let μ := columnLaw m (c+1) h
  let r := ((m-j+d : ℕ):ℝ)
  let s := ((m-j+d+1 : ℕ):ℝ)
  have hF := (feasible hm hc b).1
  have hH := (feasible hm hc b).2
  have hi (e) : Integrable (price H z e) μ := actualPrice H z e (ratio_nonnegative _ _ _) ht hh
    (fullCompetitor hm (Nat.succ_le_succ hc) univ)
  have gr (e) := groups j b z e h hh (by simpa only [Fintype.card_fin] using (show j < m by omega)) hF hH hi
  have g0 : (∫ v,incLevel F H z d v ∂μ)=(h/(r+h)) • ∫ v,mixture F H z d v ∂μ := by
    simpa only [Fintype.card_fin] using gr d
  have g1 : (∫ v,incLevel F H z (d+1) v ∂μ)=(h/(s+h)) • ∫ v,mixture F H z (d+1) v ∂μ := by
    simpa only [Fintype.card_fin,Nat.add_assoc] using gr (d+1)
  have sz : 0 < s := by change 0 < ((m-j+d+1:ℕ):ℝ); positivity
  have eq := balances j b z d h hh hF hH hi
  change (∫ v,price H z (d+1) v ∂μ)=_ at eq
  rw [g0,g1,add_sub_assoc,subtractChance h s hh sz] at eq
  exact eq

/-- The zero-ghost row receives contributions only from a zero-ghost old
winner whose newly selected clock is ordinary. -/
theorem zero {m c j : ℕ} (groups : GroupLaw (R:=Fin m) (C:=Fin (c+1))) (balances : IntegratedLaw (R:=Fin m) (C:=Fin (c+1))) (hm : j+1 ≤ m) (hc : j ≤ c) (b : Fin (c+1)) (z : ℂ)
    (ht : max z.re 0 * ratio (j+1) m (c+1) < 1) {h : ℝ} (hh : 0 < h) :
    let F := small (R:=Fin m) j univ b
    let H := family (R:=Fin m) (j+1) (univ : Set (Fin (c+1)))
    let r := ((m-j : ℕ):ℝ)
    columnExpectation (recordedData H z 0) h =
      (r/(r+h)) • columnExpectation (mixedData F H z 0) h := by
  let F := small (R:=Fin m) j univ b
  let H := family (R:=Fin m) (j+1) (univ : Set (Fin (c+1)))
  let μ := columnLaw m (c+1) h
  let r := ((m-j : ℕ):ℝ)
  have hF := (feasible hm hc b).1
  have hH := (feasible hm hc b).2
  have hi (e) : Integrable (price H z e) μ := actualPrice H z e (ratio_nonnegative _ _ _) ht hh
    (fullCompetitor hm (Nat.succ_le_succ hc) univ)
  have gr := groups j b z 0 h hh (by simpa only [Fintype.card_fin] using (show j < m by omega)) hF hH hi
  have g0 : (∫ v,incLevel F H z 0 v ∂μ)=(h/(r+h)) • ∫ v,mixture F H z 0 v ∂μ := by
    simpa only [Fintype.card_fin,Nat.add_zero] using gr
  have reg := regular (R:=Fin m) (C:=Fin (c+1)) h hh
  have hb : ∀ᵐ v ∂μ, price H z 0 v = mixture F H z 0 v-incLevel F H z 0 v ∧
      (∑ q ∈ level F 0,raw q F H z v)=mixture F H z 0 v := by
    filter_upwards [reg] with v hv
    obtain ⟨hx,hw,_,hu⟩ := hv
    obtain ⟨p,hp⟩ := hu _ hF
    obtain ⟨s,hs⟩ := hu _ hH
    exact ⟨(balance j b z 0 v hw hx p s hp hs).2,(sums j b z 0 v p s hp hs).1⟩
  have hmixed : Integrable (mixture F H z 0) μ :=
    (integrable_finsetSum _ (fun p _ => rawIntegrable μ F H z hi p)).congr (hb.mono (fun _ hp => hp.2))
  have rz : 0 < r := by change 0 < ((m-j:ℕ):ℝ); exact_mod_cast (show 0 < m-j by omega)
  change (∫ v,price H z 0 v ∂μ)=_
  rw [integral_congr_ae (hb.mono (fun _ hp => hp.1)),integral_sub hmixed
    (levelIntegrable μ F H z hi 0),g0,subtractChance h r hh rz] <;> rfl

end WastlundGhostStageIndependent
