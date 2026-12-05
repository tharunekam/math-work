import Q3MaskGeometry
import Q3EncodingTable

open scoped Classical BigOperators

namespace MathFleet.W58.Q3Mask

open MathFleet.W58.Q3Certificate MathFleet.W58.Q3Sampling

set_option maxRecDepth 100000
set_option maxHeartbeats 0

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
    · exact (congrArg₂ (fun a b : Fin 8 => H.Adj (label s a) (label s b))
        hw.symm he.symm).to_iff
    · have same := (congrArg₂ (fun a b : Fin 8 => H.Adj (label s a) (label s b))
        he.symm hw.symm).to_iff
      exact same.trans ⟨fun h => h.symm, fun h => h.symm⟩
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
  unfold Realizes at hg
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
