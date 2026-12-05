import Q3MaskLayout

open scoped Classical BigOperators

namespace MathFleet.W58.Q3Mask

open MathFleet.W58.Q3Certificate MathFleet.W58.Q3Sampling

variable {n : ℕ}

def label (s : Frame n) (w : Fin 8) : Cube n :=
  toggle ((localBits w).map s.2) s.1

/-- The labelled chart sends each of the twelve local cube edges to a true
single-coordinate ambient edge. -/
theorem label_step (s : Frame n) (w : Fin 8) (i : Fin 3) :
    label s (stepWord w i) = toggle {s.2 i} (label s w) := by
  funext k
  by_cases hk : ∃ j : Fin 3, s.2 j = k
  · obtain ⟨a, rfl⟩ := hk
    have ht := nextBits w i a
    by_cases hi : a = i
    · subst a
      by_cases hw : i ∈ localBits w <;>
        by_cases hnext : i ∈ localBits (stepWord w i) <;> simp_all [label, toggle]
    · by_cases hw : a ∈ localBits w <;>
        by_cases hnext : a ∈ localBits (stepWord w i) <;> simp_all [label, toggle]
  · have hm (z : Fin 8) : k ∉ (localBits z).map s.2 := by
      intro h
      obtain ⟨a, _, he⟩ := Finset.mem_map.mp h
      exact hk ⟨a, he⟩
    have hn : k ≠ s.2 i := fun h => hk ⟨i, h.symm⟩
    simp [label, toggle, hm, hn]

def firstAt (H : SimpleGraph (Cube n)) (s : Frame n) (w : Fin 8) (i : Fin 3) : Prop :=
  H.Adj (label s w) (label s (stepWord w i))

/-- Every coordinate incidence bit of the pulled-back graph agrees with its mask. -/
def Realizes (H : SimpleGraph (Cube n)) (s : Frame n) (g : Fin 4096) : Prop :=
  ∀ (w : Fin 8) (i : Fin 3),
    maskBit g.val w i = if firstAt H s w i then 1 else 0

private lemma boolBitInt (p : Prop) (k : ℕ) (h : k = if p then 1 else 0) :
    (if p then (1 : ℤ) else 0) = (k : ℤ) := by
  by_cases hp : p <;> simp_all

theorem root_bit (H : SimpleGraph (Cube n)) (s : Frame n) (g : Fin 4096)
    (hg : Realizes H s g) (w : Fin 8) (p : Equiv.Perm (Fin 3)) :
    edgeValue H (reroot (localBits w) p s) = (maskBit g.val w (p 0) : ℤ) := by
  change (if H.Adj (label s w) (toggle {s.2 (p 0)} (label s w)) then (1 : ℤ) else 0) = _
  rw [← label_step]
  exact boolBitInt _ _ (hg w (p 0))

theorem step_interchange : ∀ (w : Fin 8) (i j : Fin 3),
    stepWord (stepWord w i) j = stepWord (stepWord w j) i := by decide +kernel

theorem transverse_state (H : SimpleGraph (Cube n)) (s : Frame n) (g : Fin 4096)
    (hg : Realizes H s g) (w : Fin 8) (p : Equiv.Perm (Fin 3)) (j : Fin 3) :
    faceState H (reroot (localBits w) p s) j = maskState g.val w (p 0) (p j) := by
  change 4 * (if H.Adj (toggle {s.2 (p j)} (label s w))
    (toggle {s.2 (p j)} (toggle {s.2 (p 0)} (label s w))) then 1 else 0) +
    2 * (if H.Adj (label s w) (toggle {s.2 (p j)} (label s w)) then 1 else 0) +
    (if H.Adj (toggle {s.2 (p 0)} (label s w))
      (toggle {s.2 (p j)} (toggle {s.2 (p 0)} (label s w))) then 1 else 0) = _
  unfold Realizes at hg
  simp only [← label_step, maskState, hg, firstAt]
  exact congrArg (fun z : Fin 8 =>
    4 * (if H.Adj (label s (stepWord w (p j))) (label s z) then (1 : ℕ) else 0) +
      2 * (if H.Adj (label s w) (label s (stepWord w (p j))) then 1 else 0) +
      (if H.Adj (label s (stepWord w (p 0)))
        (label s (stepWord (stepWord w (p 0)) (p j))) then 1 else 0))
    (step_interchange w (p 0) (p j))

/-- The twelve source positions of the integer certificate now evaluate to
actual edge and face statistics of the original graph. -/
theorem frame_bound (H : SimpleGraph (Cube n)) (s : Frame n) (g : Fin 4096)
    (hg : Realizes H s g) (hf : noFullFace g.val = true) :
    (∑ e : Fin 12,
      (10000 * edgeValue H (reroot (localBits (low e)) (slotAxes e) s) +
       gramValue H gram (reroot (localBits (low e)) (slotAxes e) s))) ≤ 74400 := by
  calc
    _ = combined g.val := by
      apply Finset.sum_congr rfl
      intro e _
      simp only [localValue, gramValue, root_bit H s g hg, transverse_state H s g hg,
        Int.toNat_natCast]
    _ ≤ 74400 := localScore_le g hf

end MathFleet.W58.Q3Mask

#print axioms MathFleet.W58.Q3Mask.frame_bound
