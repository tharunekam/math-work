import BosePhaseLaps

/-! Sublinear-size certificates for two scalar-related laps. -/

namespace W91.BosePhaseRectangles

open W91.BosePhaseLaps

variable {F : Type*} [Field F] [DecidableEq F]

/-- A piece carries its length and end state. The array of forms serves every piece. -/
def piecesOK (B : ℕ) (z : F) (c : ℕ → State F) (last : State F) :
    List (ℕ × State F) → State F → Bool
  | [], s => decide (s = last)
  | (k,e)::cs, s =>
    decide (k ≤ B ∧ e = (dot (c k) s,dot (c (k+1)) s) ∧
      (List.range k).all (fun i => decide (dot (c i) s ≠ 1 ∧ z*dot (c i) s ≠ 1)) = true) &&
      piecesOK B z c last cs e

/-- Separate groups may be checked and joined without re-evaluating any dot products. -/
theorem piecesOK_join {B : ℕ} {z : F} {c : ℕ → State F} {xs ys : List (ℕ × State F)}
    {s m last : State F} (hx : piecesOK B z c m xs s = true)
    (hy : piecesOK B z c last ys m = true) : piecesOK B z c last (xs++ys) s = true := by
  induction xs generalizing s with
  | nil =>
    have he : s = m := by simpa [piecesOK] using hx
    simpa only [List.nil_append,he] using hy
  | cons entry xs ih =>
    obtain ⟨k,e⟩ := entry
    simp only [piecesOK,Bool.and_eq_true] at hx
    simp only [List.cons_append,piecesOK,Bool.and_eq_true]
    exact ⟨hx.1,ih (s := e) hx.2⟩

private theorem pieces_sound (t n : F) (B : ℕ) (z : F) (c : ℕ → State F)
    (hc : ∀ i ≤ B+1, c i = form t n i) (last : State F) (cs : List (ℕ × State F))
    (s : State F) (h : piecesOK B z c last cs s = true) :
    atTime t n s (cs.map Prod.fst).sum = last ∧
    ∀ i < (cs.map Prod.fst).sum, (atTime t n s i).1 ≠ 1 ∧ z*(atTime t n s i).1 ≠ 1 := by
  induction cs generalizing s with
  | nil =>
    have he : s = last := by simpa [piecesOK] using h
    exact ⟨he, by simp⟩
  | cons entry cs ih =>
    obtain ⟨k,e⟩ := entry
    simp only [piecesOK,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hk,he,hlocal⟩,hrest⟩ := h
    have hstep : atTime t n s k = e := by
      rw [he,hc k (by omega),hc (k+1) (by omega)]
      exact (jump_eq t n s k).symm
    have small (j : ℕ) (hj : j < k) :
        (atTime t n s j).1 ≠ 1 ∧ z*(atTime t n s j).1 ≠ 1 := by
      have valid : dot (c j) s ≠ 1 ∧ z*dot (c j) s ≠ 1 :=
        of_decide_eq_true (List.all_eq_true.mp hlocal j (List.mem_range.mpr hj))
      simpa only [hc j (by omega),dot_form] using valid
    have rest := ih e hrest
    refine ⟨?_,?_⟩
    · change atTime t n s (k+(cs.map Prod.fst).sum) = last
      rw [atTime_add,hstep]
      exact rest.1
    · intro i hi
      change i < k+(cs.map Prod.fst).sum at hi
      by_cases hi' : i < k
      · exact small i hi'
      · have hsum : k+(i-k)=i := by omega
        have hs : atTime t n s i = atTime t n e (i-k) := calc
          atTime t n s i = atTime t n s (k+(i-k)) := congrArg (atTime t n s) hsum.symm
          _ = atTime t n (atTime t n s k) (i-k) := atTime_add t n s k (i-k)
          _ = atTime t n e (i-k) := congrArg (fun a => atTime t n a (i-k)) hstep
        rw [hs]
        exact rest.2 (i-k) (by omega)

/-- With block width near the square root of the lap length, the number of
supplied coefficient pairs and end states is O(sqrt d). All site comparisons
are evaluated from those pairs. -/
theorem avoid_of_rectangles (t n z : F) (s : State F) (d B : ℕ) (c : ℕ → State F)
    (cs : List (ℕ × State F)) (hzero : c 0 = (1,0))
    (hnext : ∀ i : Fin (B+1), c (i.val+1) = nextForm t n (c i.val))
    (hlen : (cs.map Prod.fst).sum = d)
    (hok : piecesOK B z c (scale z s) cs s = true) (hfinal : z*(z*s.1) ≠ 1) :
    ∀ i : Fin (2*d+1), (atTime t n s i.val).1 ≠ 1 := by
  have hc := forms_eq t n c (B+1) hzero (fun i hi => hnext ⟨i,hi⟩)
  have h := pieces_sound t n B z c hc (scale z s) cs s hok
  rw [hlen] at h
  exact avoid_of_scalar_lap t n z s d h.1 h.2 hfinal

end W91.BosePhaseRectangles
