import Init
namespace CayleyGrowth.FrameDetection

private theorem count_or_le {X : Type} (xs : List X) (p q : X → Bool) :
    xs.countP (fun x => p x || q x) ≤ xs.countP p + xs.countP q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;>
      simp [hp, hq] at * <;> omega

/-- If any one incorrect candidate coincides on at most k frame states,
the union of all incorrect coincidences covers at most k per candidate. -/
theorem coincidences {X A : Type} (states : List X) (candidates : List A)
    (agrees : A → X → Bool) (k : Nat)
    (bound : ∀ a ∈ candidates, states.countP (agrees a) ≤ k) :
    states.countP (fun x => candidates.any (fun a => agrees a x)) ≤ candidates.length*k := by
  induction candidates with
  | nil => simp
  | cons a rest ih =>
    have ha := bound a (List.mem_cons_self ..)
    have hr := ih (fun b hb => bound b (List.mem_cons_of_mem _ hb))
    have h := count_or_le states (agrees a) (fun x => rest.any fun b => agrees b x)
    simpa only [List.any_cons, List.length_cons] using
      (show states.countP (fun x => agrees a x || rest.any (fun b => agrees b x)) ≤
        (rest.length+1)*k from by rw [Nat.add_mul, Nat.one_mul]; omega)

private theorem uncovered {X : Type} (states : List X) (p : X → Bool)
    (lt : states.countP p < states.length) : ∃ x ∈ states, p x = false := by
  induction states with
  | nil => simp at lt
  | cons x xs ih =>
    cases h : p x with
    | false => exact ⟨x,List.mem_cons_self ..,h⟩
    | true =>
      have ht : xs.countP p < xs.length := by
        simpa [List.countP_cons,h] using lt
      obtain ⟨y,hy,ey⟩ := ih ht
      exact ⟨y,List.mem_cons_of_mem _ hy,ey⟩

theorem separating_frame {X A : Type} (states : List X) (candidates : List A)
    (agrees : A → X → Bool) (k : Nat)
    (bound : ∀ a ∈ candidates, states.countP (agrees a) ≤ k)
    (few : candidates.length*k < states.length) :
    ∃ x ∈ states, candidates.any (fun a => agrees a x) = false :=
  uncovered states _ (Nat.lt_of_le_of_lt (coincidences states candidates agrees k bound) few)

end CayleyGrowth.FrameDetection
#print axioms CayleyGrowth.FrameDetection.coincidences
#print axioms CayleyGrowth.FrameDetection.separating_frame
