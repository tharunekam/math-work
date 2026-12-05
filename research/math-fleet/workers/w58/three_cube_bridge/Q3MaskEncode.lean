import Q3MaskGeometry

open scoped Classical BigOperators

namespace MathFleet.W58.Q3Mask

open MathFleet.W58.Q3Certificate MathFleet.W58.Q3Sampling

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Pack the twelve local edge indicators into their lexicographic bit positions. -/
def encode (b : Fin 12 → Bool) : Fin 4096 :=
  ⟨(∑ e : Fin 12, if b e then 2^e.val else 0) % 4096, Nat.mod_lt _ (by decide)⟩

private theorem decode : ∀ (b : Fin 12 → Bool) (e : Fin 12),
    edgeBit (encode b).val e.val = if b e then 1 else 0 := by decide +kernel

private theorem endpoint_pair : ∀ (w : Fin 8) (i : Fin 3),
    let e := edgeId w i
    (w = low e ∧ stepWord w i = stepWord (low e) (axis e)) ∨
      (w = stepWord (low e) (axis e) ∧ stepWord w i = low e) := by decide +kernel

def squareTest (g : Fin 4096) : Prop :=
  ∀ (w : Fin 8) (i j : Fin 3), i ≠ j →
    ¬ (maskBit g.val w i = 1 ∧ maskBit g.val w j = 1 ∧
       maskBit g.val (stepWord w i) j = 1 ∧ maskBit g.val (stepWord w j) i = 1)

private instance (g : Fin 4096) : Decidable (squareTest g) := by
  unfold squareTest
  infer_instance

private theorem faceMask : ∀ g : Fin 4096, noFullFace g.val = true ↔ squareTest g := by
  decide +kernel

variable {n : ℕ}

noncomputable def frameMask (H : SimpleGraph (Cube n)) (s : Frame n) : Fin 4096 :=
  encode (fun e : Fin 12 => decide (firstAt H s (low e) (axis e)))

theorem realizes_frameMask (H : SimpleGraph (Cube n)) (s : Frame n) :
    Realizes H s (frameMask H s) := by
  intro w i
  let e := edgeId w i
  have hends := endpoint_pair w i
  change (w = low e ∧ stepWord w i = stepWord (low e) (axis e)) ∨
    (w = stepWord (low e) (axis e) ∧ stepWord w i = low e) at hends
  have ha : firstAt H s (low e) (axis e) ↔ firstAt H s w i := by
    rcases hends with ⟨hw, he⟩ | ⟨hw, he⟩
    · change H.Adj _ _ ↔ H.Adj (label s w) (label s (stepWord w i))
      rw [he, hw]
    · change H.Adj _ _ ↔ H.Adj (label s w) (label s (stepWord w i))
      rw [he, hw]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
  change edgeBit (encode _).val e.val = _
  rw [decode]
  simp [ha]

def NoCoordinateSquare (H : SimpleGraph (Cube n)) : Prop :=
  ∀ (v : Cube n) (i j : Fin n), i ≠ j → ¬ (
    H.Adj v (toggle {i} v) ∧ H.Adj v (toggle {j} v) ∧
    H.Adj (toggle {i} v) (toggle {j} (toggle {i} v)) ∧
    H.Adj (toggle {j} v) (toggle {i} (toggle {j} v)))

private lemma adj_of_bit (p : Prop) (h : (if p then (1:ℕ) else 0) = 1) : p := by
  by_contra hp
  simp [hp] at h

theorem noFullFace_frameMask (H : SimpleGraph (Cube n)) (s : Frame n)
    (hf : NoCoordinateSquare H) : noFullFace (frameMask H s).val = true := by
  apply (faceMask _).mpr
  intro w i j hij
  rintro ⟨ha, hb, hc, hd⟩
  have hg := realizes_frameMask H s
  rw [hg] at ha hb hc hd
  have hn := hf (label s w) (s.2 i) (s.2 j) (fun e => hij (s.2.injective e))
  simp only [← label_step] at hn
  exact hn ⟨adj_of_bit _ ha, adj_of_bit _ hb, adj_of_bit _ hc, adj_of_bit _ hd⟩

theorem every_frame_bound (H : SimpleGraph (Cube n)) (hf : NoCoordinateSquare H)
    (s : Frame n) :
    (∑ e : Fin 12,
      (10000 * edgeValue H (reroot (localBits (low e)) (slotAxes e) s) +
       gramValue H gram (reroot (localBits (low e)) (slotAxes e) s))) ≤ 74400 :=
  frame_bound H s (frameMask H s) (realizes_frameMask H s) (noFullFace_frameMask H s hf)

theorem sampled_score_bound (H : SimpleGraph (Cube n)) (hf : NoCoordinateSquare H) :
    12 * (10000 * (∑ s : Frame n, edgeValue H s) + ∑ s : Frame n, gramValue H gram s) ≤
      (Fintype.card (Frame n) : ℤ) * 74400 :=
  transfer H gram (fun e => localBits (low e)) slotAxes (every_frame_bound H hf)

end MathFleet.W58.Q3Mask

#print axioms MathFleet.W58.Q3Mask.sampled_score_bound
