import W69Grammar
import Mathlib.Data.Finset.Prod

/-! # Cubic lower and upper counts for the six-block ternary language -/

namespace W69Grammar

private def runs : List ℕ → List ℕ
  | [] => []
  | n :: ns => 1 :: (zeros n ++ runs ns)

private theorem split_zero_runs (n m : ℕ) (xs ys : List ℕ)
    (hx : xs = [] ∨ ∃ t, xs = 1 :: t) (hy : ys = [] ∨ ∃ t, ys = 1 :: t)
    (h : List.replicate n 0 ++ xs = List.replicate m 0 ++ ys) :
    n = m ∧ xs = ys := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact ⟨rfl, by simpa using h⟩
    | succ m =>
      rcases hx with rfl | ⟨t,rfl⟩ <;> simp [List.replicate_succ] at h
  | succ n ih =>
    cases m with
    | zero =>
      rcases hy with rfl | ⟨t,rfl⟩ <;> simp [List.replicate_succ] at h
    | succ m =>
      have he : List.replicate n 0 ++ xs = List.replicate m 0 ++ ys := by
        simpa [List.replicate_succ] using h
      obtain ⟨hm,hw⟩ := ih m he
      exact ⟨congrArg Nat.succ hm,hw⟩

private theorem runs_injective : Function.Injective runs := by
  intro x
  induction x with
  | nil =>
    intro y h
    cases y with
    | nil => rfl
    | cons y ys => simp [runs] at h
  | cons x xs ih =>
    intro y h
    cases y with
    | nil => simp [runs] at h
    | cons y ys =>
      have separate (a : List ℕ) : runs a = [] ∨ ∃ t, runs a = 1 :: t := by
        cases a <;> simp [runs]
      have h' : List.replicate (6*x) 0 ++ runs xs = List.replicate (6*y) 0 ++ runs ys := by
        simpa [runs,zeros] using h
      obtain ⟨hxy,hs⟩ := split_zero_runs _ _ _ _ (separate xs) (separate ys) h'
      have he : x = y := by omega
      exact congrArg₂ List.cons he (ih hs)

private theorem word_runs (a b c : ℕ) : word a b c = runs [a,c,c,b,b,a] := by
  simp [word, runs, body, pair, wrap, List.append_assoc]

/-- Different parameter triples generate different words. -/
theorem word_injective : Function.Injective (fun p : ℕ × ℕ × ℕ => word p.1 p.2.1 p.2.2) := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  change word a b c = word d e f at h
  rw [word_runs,word_runs] at h
  have h' := runs_injective h
  simp only [List.cons.injEq] at h'
  simp_all

/-- At the explicit length cutoff the language contains at least a cube of words. -/
theorem cubic_lower_certificate (t : ℕ) :
    ∃ F : Finset (List ℕ), F.card = (t+1)^3 ∧
      ∀ w ∈ F, w ∈ grammar.language ∧ w.length ≤ 36*t+6 := by
  let R := Finset.range (t+1)
  let P := R ×ˢ (R ×ˢ R)
  let f := fun p : ℕ × ℕ × ℕ => word p.1 p.2.1 p.2.2
  refine ⟨P.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ word_injective]
    simp [P,R,pow_succ, Nat.mul_assoc]
  · intro w hw
    obtain ⟨⟨a,b,c⟩,hp,rfl⟩ := Finset.mem_image.mp hw
    have h := Finset.mem_product.mp hp
    have h' := Finset.mem_product.mp h.2
    have ha : a < t + 1 := Finset.mem_range.mp h.1
    have hb : b < t + 1 := Finset.mem_range.mp h'.1
    have hc : c < t + 1 := Finset.mem_range.mp h'.2
    change word a b c ∈ grammar.language ∧ (word a b c).length ≤ _
    exact ⟨(mem_language_iff _).mpr ⟨a,b,c,rfl⟩, by rw [word_length]; omega⟩

end W69Grammar
