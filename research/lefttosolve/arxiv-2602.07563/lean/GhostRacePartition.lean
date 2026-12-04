import GhostLevelWeights
import GhostOutsideEdge

noncomputable section
open Set MeasureTheory
open scoped Classical BigOperators
namespace WastlundGhostRacePartition
open WastlundGhostPhysical WastlundGhostDeletion WastlundGhostSwitch WastlundGhostStatistic
open WastlundGhostEdge WastlundGhostMixed WastlundGhostFixedRace WastlundAdaptiveRace

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
abbrev P := Finset (Edge R C)
def level (F : Set (P (R:=R) (C:=C))) (d : ℕ) : Finset (P (R:=R) (C:=C)) :=
  Finset.univ.filter (fun p => p∈F ∧ (ghostColumns p).card=d)

theorem selectLevel (F : Set (P (R:=R) (C:=C))) (w : R → C → ℝ) (x : C → ℝ)
    (p : P) (hp : uniqueBest F w x p) (d : ℕ) (f : P (R:=R) (C:=C) → ℂ) :
    (∑ q ∈ level F d, if best F w x q then f q else 0)=
      if (ghostColumns p).card=d then f p else 0 := by
  classical
  by_cases hc : (ghostColumns p).card=d
  · have inc : p∈level F d := by simp [level,hp.1.1,hc]
    rw [if_pos hc,Finset.sum_eq_single p]
    · exact if_pos hp.1
    · intro q _ hne
      exact if_neg (fun h => hne (hp.2 q h))
    · intro hn
      exact (hn inc).elim
  · rw [if_neg hc]
    apply Finset.sum_eq_zero
    intro q hq
    apply if_neg
    intro h
    have he := hp.2 q h
    have hh := (Finset.mem_filter.mp hq).2.2
    exact hc (he ▸ hh)

theorem recordEq (F : Set (P (R:=R) (C:=C))) (w : R → C → ℝ) (x : C → ℝ)
    (p : P) (hp : uniqueBest F w x p) (d : ℕ) (z : ℂ) :
    recorded F w x z d = if (ghostColumns p).card=d then Complex.exp (z*(amount w x p:ℂ)) else 0 := by
  by_cases h : (ghostColumns p).card=d
  · rw [if_pos h]; exact onWinner z hp h
  · rw [if_neg h]
    apply absent
    rintro ⟨s,hs,hd⟩
    exact h ((congrArg (fun t => (ghostColumns t).card) (uniqueEq hp hs)).trans hd)

theorem oneBit (k : ℕ) (b : C) (w : R → C → ℝ) (x : C → ℝ) (hw : ∀ r c,0 ≤ w r c)
    (hx : ∀ c,0 ≤ x c) (p s : P) (hp : uniqueBest (small k univ b) w x p)
    (hs : uniqueBest (family (k+1) univ) w x s) :
    (ghostColumns s).card=(ghostColumns p).card ∨ (ghostColumns s).card=(ghostColumns p).card+1 := by
  have nest := WastlundGhostPhysicalNesting.physicalNested k univ b w x |amount w x s|
    (abs_nonneg _) hw hx p s hp hs.1 (le_abs_self _)
  have card : s.card=p.card+1 := by rw [hs.1.1.2.1,hp.1.1.1.2.1]
  obtain ⟨e,_,_,h⟩ := WastlundGhostOutsideEdge.ghostChange p s hp.1.1.1.1 hs.1.1.1 card nest
  by_cases g : e.val.1=none
  · exact Or.inr (by simpa only [if_pos g] using h)
  · exact Or.inl (by simpa only [if_neg g,Nat.add_zero] using h)

theorem sums (k : ℕ) (b : C) (z : ℂ) (d : ℕ) (v : Board R C)
    (p s : P) (hp : uniqueBest (small k univ b) (fun r j => (v j).2 r) (fun j => (v j).1) p)
    (hs : uniqueBest (family (k+1) univ) (fun r j => (v j).2 r) (fun j => (v j).1) s) :
    let F := small (R:=R) k univ b
    let H := family (R:=R) (k+1) (univ : Set C)
    let w (r : R) (j : C) := (v j).2 r
    let x (j : C) := (v j).1
    (∑ q ∈ level F d, raw q F H z v)=mixed F H w x z d ∧
    (∑ q ∈ level F d, increment q F H z v)=
      if (ghostColumns p).card=d then recorded H w x z (d+1) else 0 := by
  dsimp only
  let F := small (R:=R) k univ b
  let H := family (R:=R) (k+1) (univ : Set C)
  let w (r : R) (j : C) := (v j).2 r
  let x (j : C) := (v j).1
  constructor
  · unfold raw mixed
    rw [selectLevel F w x p hp d (fun _ => fullValue H w x z), recordEq F w x p hp d 0]
    by_cases hd : (ghostColumns p).card=d <;> simp [hd,H,w,x]
  · unfold increment
    rw [selectLevel F w x p hp d (fun q => recorded H w x z ((ghostColumns q).card+1))]
    by_cases hd : (ghostColumns p).card=d <;> simp [hd,H,w,x]

end WastlundGhostRacePartition
