import AllLengths
import Walk

namespace A087597.DigitLanguage

/-- All accepted words of the specified length, starting at the given state. -/
def acceptedWords (s : Nat) : Nat → List (List Nat)
  | 0 => if s = 0 then [] else [[]]
  | k+1 => (List.range 10).flatMap (fun d =>
      (acceptedWords (transition s d) k).map (fun w => d :: w))

private theorem flatten_length {α β : Type} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = (xs.map (fun x => (f x).length)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.length_append, List.map_cons,
      List.sum_cons, ih]

theorem enumeration_length (k s : Nat) : (acceptedWords s k).length = words s k := by
  induction k generalizing s with
  | zero => by_cases h : s = 0 <;> simp [h, acceptedWords, words]
  | succ k ih => simp only [acceptedWords, words, flatten_length, List.length_map, ih]

private theorem member_of_finished {ds : List Nat} (s : Nat)
    (hd : ∀ d ∈ ds, d < 10) (h : finish s ds ≠ 0) :
    ds ∈ acceptedWords s ds.length := by
  induction ds generalizing s with
  | nil => simpa [acceptedWords, finish] using h
  | cons d ds ih =>
    simp only [List.length_cons, acceptedWords, List.mem_flatMap]
    refine ⟨d, List.mem_range.mpr (hd d (by simp)), List.mem_map.mpr ?_⟩
    exact ⟨ds, ih _ (fun a ha => hd a (List.mem_cons_of_mem _ ha)) h, rfl⟩

private theorem walk_shape (x : Fin 10) (ys : List (Fin 10)) :
    (walkWord x ys).length = ys.length ∧ ∀ d ∈ walkWord x ys, d < 10 := by
  induction ys generalizing x with
  | nil => simp [walkWord]
  | cons y ys ih =>
    obtain ⟨hl, hd⟩ := ih y
    constructor
    · simp only [walkWord, List.length_cons, hl]
    · intro d hm
      rcases List.mem_cons.mp hm with h | h
      · subst d
        exact (by decide : ∀ x y : Fin 10, stepSize x y < 10) x y
      · exact hd d h

/-- A finite explicit list covers every physical word and obeys the growth bound. -/
theorem physical_word_cover (k : Nat) :
    ∃ ws : List (List Nat),
      (∀ (x : Fin 10) (ys : List (Fin 10)), ys.length = k → walkWord x ys ∈ ws) ∧
      1000000^k * ws.length ≤ 8952455^k * weight 31 := by
  refine ⟨acceptedWords 31 k, ?_, ?_⟩
  · intro x ys hy
    obtain ⟨hl, hd⟩ := walk_shape x ys
    have hm := member_of_finished 31 hd (accepts_from_full x ys)
    rwa [hl,hy] at hm
  · rw [enumeration_length]
    exact all_lengths k 31 (by decide)

#print axioms A087597.DigitLanguage.physical_word_cover
end A087597.DigitLanguage
