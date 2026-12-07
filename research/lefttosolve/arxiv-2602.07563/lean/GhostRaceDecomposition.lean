import GhostRacePartition

noncomputable section
open Set MeasureTheory
open scoped Classical BigOperators
namespace WastlundGhostRaceDecomposition
open WastlundGhostPhysical WastlundGhostDeletion WastlundGhostSwitch WastlundGhostStatistic
open WastlundGhostEdge WastlundGhostMixed WastlundGhostFixedRace WastlundAdaptiveRace
open WastlundGhostRacePartition

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

def incLevel (F H : Set (P (R:=R) (C:=C))) (z : ℂ) (d : ℕ) (v : Board R C) : ℂ :=
  ∑ q ∈ level F d, increment q F H z v

private theorem adjacent (i j d : ℕ) (V : ℂ) (h : j=i ∨ j=i+1) :
    (if j=d+1 then V else 0) =
      (if i=d then if j=d+1 then V else 0 else 0)+
      (if i=d+1 then V else 0)-(if i=d+1 then if j=d+2 then V else 0 else 0) := by
  rcases h with rfl | rfl <;> split_ifs <;> first | (exfalso; omega) | ring

private theorem zeroCount (i j : ℕ) (V : ℂ) (h : j=i ∨ j=i+1) :
    (if j=0 then V else 0) =
      (if i=0 then V else 0)-(if i=0 then if j=1 then V else 0 else 0) := by
  rcases h with rfl | rfl <;> split_ifs <;> first | (exfalso; omega) | ring

/-- Pointwise level balance. Its three contributions are the increments
from the old level and all configurations from the new level less its own
increments. Physical uniqueness excludes every other smaller support. -/
theorem balance (k : ℕ) (b : C) (z : ℂ) (d : ℕ) (v : Board R C)
    (hw : ∀ r c,0 ≤ (v c).2 r) (hx : ∀ c,0 ≤ (v c).1)
    (p s : P) (hp : uniqueBest (small k univ b) (fun r j => (v j).2 r) (fun j => (v j).1) p)
    (hs : uniqueBest (family (k+1) univ) (fun r j => (v j).2 r) (fun j => (v j).1) s) :
    let F := small (R:=R) k univ b
    let H := family (R:=R) (k+1) (univ : Set C)
    let w (r : R) (j : C) := (v j).2 r
    let x (j : C) := (v j).1
    recorded H w x z (d+1)=incLevel F H z d v+mixed F H w x z (d+1)-incLevel F H z (d+1) v ∧
    recorded H w x z 0=mixed F H w x z 0-incLevel F H z 0 v := by
  let F := small (R:=R) k univ b
  let H := family (R:=R) (k+1) (univ : Set C)
  let w (r : R) (j : C) := (v j).2 r
  let x (j : C) := (v j).1
  let V := Complex.exp (z*(amount w x s:ℂ))
  let i := (ghostColumns p).card
  let j := (ghostColumns s).card
  have hb : j=i ∨ j=i+1 := oneBit k b w x hw hx p s hp hs
  have hm (l : ℕ) : mixed F H w x z l = if i=l then V else 0 := by
    rw [mixed,recordEq F w x p hp l 0,fullWinner H w x z s hs]
    by_cases hi : i=l <;> simp [V,i] at hi ⊢ <;> simp [hi]
  have he (l : ℕ) : incLevel F H z l v =
      if i=l then if j=l+1 then V else 0 else 0 := by
    have e := (sums k b z l v p s hp hs).2
    rw [recordEq H w x s hs (l+1) z] at e
    exact e
  have hg (l : ℕ) : recorded H w x z l=if j=l then V else 0 := recordEq H w x s hs l z
  change recorded H w x z (d+1)=incLevel F H z d v+mixed F H w x z (d+1)-incLevel F H z (d+1) v ∧
    recorded H w x z 0=mixed F H w x z 0-incLevel F H z 0 v
  rw [hg,hg,he,he,he,hm,hm]
  exact ⟨adjacent i j d V hb,zeroCount i j V hb⟩

end WastlundGhostRaceDecomposition
