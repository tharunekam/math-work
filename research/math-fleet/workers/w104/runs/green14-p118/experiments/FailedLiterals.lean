import SplitPins

namespace Green14Packed.Sweep.Iteration

/-- Lane i tests the contrary value for the i-th proposed forced literal. -/
def probeFits (w red blue : Nat) (base : State) : Nat → List (Fin 218 × Bool) → Bool
  | _, [] => true
  | i, (p, value)::rest =>
    fastCover w red blue (.leaf i) (paint w base p (!value)) &&
      probeFits w red blue base (i+1) rest

theorem probeFits_sound {w red blue : Nat} {base : State} {c : Nat → Bool}
    (nr : NoRedTriples c) (nb : NoBlueRuns c) (valid : uniform w c base)
    (fuel : Nat)
    (dead : killed w (fun _ => Green14Packed.lowMask (218*w)) fuel (packedStart w red blue) = true)
    (points : List (Fin 218 × Bool)) (i : Nat)
    (fit : probeFits w red blue base i points = true) : agrees c points := by
  induction points generalizing i with
  | nil => intro q hq; simp at hq
  | cons pv rest ih =>
    rcases pv with ⟨p,v⟩
    rw [probeFits, Bool.and_eq_true] at fit
    have color : c p.val = v := by
      by_cases h : c p.val = v
      · exact h
      apply False.elim
      have opposite : c p.val = !v := by
        cases e : c p.val <;> cases v <;> simp_all
      have next : uniform w c (paint w base p (!v)) := by
        rw [← opposite]
        exact fun l hl => paint_realizes hl (valid l hl) p
      obtain ⟨l,hl,real⟩ := fastCover_sound (.leaf i) _ fit.1 next
      exact killed_sound hl nr nb _ _ _ dead real
    exact agrees_add p v (ih (i+1) fit.2) color

theorem closeAfterProbes (w fuel : Nat) (pins forced : List (Fin 218 × Bool)) (red blue : Nat)
    (fit : probeFits w red blue (pinWidth w pins ⟨0,0,Green14Packed.lowMask (1*w)⟩) 0 forced = true)
    (dead : killed w (fun _ => Green14Packed.lowMask (218*w)) fuel (packedStart w red blue) = true)
    (finish : SolvedPins (forced ++ pins)) : SolvedPins pins := by
  intro c nr nb original
  have valid := pinWidth_sound w pins _ original (uniform_seed w c)
  have newPins := probeFits_sound nr nb valid fuel dead forced 0 fit
  apply finish c nr nb
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact newPins q hq
  · exact original q hq

#print axioms probeFits_sound
#print axioms closeAfterProbes
end Green14Packed.Sweep.Iteration
