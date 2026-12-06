import W51ResetExtremalCost

/-! Finite-width obstructions to individual wait words bound the exact
physical maxima. Every edge has a representative in an explicit finite
window, whose width depends on its first delay. -/
namespace W51.ResetLanguage
open W51.BlackPairDelay W51.MovingPair W51.ResetPathExact W51.ResetExtremalCost

theorem finite_edge (w a b : Nat) (wide : 7≤w) :
    Edge w a b ↔ ∃ x : Fin (2^(w+delay a+2)),
      x.val%2^w=a%2^w ∧ reset x.val%2^w=b%2^w := by
  constructor
  · rintro ⟨y,source,destination⟩
    let k := w+delay a+2
    let x : Fin (2^k) := ⟨y%2^k,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    have old : Agree k x.val y := mod_agree k y
    have clock : delay x.val=delay y := delay_of_agree (fun i hi => old i (by dsimp [k]; omega))
    have same : delay y=delay a := delay_of_agree (fun i hi => source i (by omega))
    have next := reset_precise w x.val y clock (by
      intro i hi
      exact old i (by dsimp [k]; omega))
    refine ⟨x,mod_of_agree ?_,mod_of_agree ?_⟩
    · intro i hi
      exact (old i (by dsimp [k]; omega)).trans (source i hi)
    · intro i hi
      exact (next i hi).trans (destination i hi)
  · rintro ⟨x,first,next⟩
    exact ⟨x.val,agree_of_mod first,agree_of_mod next⟩

def supports (w : Nat) (a : Nat) : List Nat → Prop
  | [] => True
  | d::ds => delay a=d ∧ ∃ b, Edge w a b ∧ supports w b ds

def events (word : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => delay word::events (reset word) n

theorem projected_events (w : Nat) (wide : 7≤w) (word n : Nat) :
    supports w (word%2^w) (events word n) := by
  induction n generalizing word with
  | zero => trivial
  | succ n ih =>
    refine ⟨delay_of_agree (fun i hi => mod_agree w word i (by omega)),(reset word)%2^w,?_,ih _⟩
    exact ⟨word,fun i hi => (mod_agree w word i hi).symm,
      fun i hi => (mod_agree w (reset word) i hi).symm⟩

theorem event_length (word n : Nat) : (events word n).length=n := by
  induction n generalizing word with
  | zero => rfl
  | succ n ih => simp [events,ih]

theorem event_sum (word n : Nat) : (events word n).sum=elapsed word n := by
  induction n generalizing word with
  | zero => rfl
  | succ n ih =>
    change delay word+(events (reset word) n).sum=elapsed word (n+1)
    rw [ih,W51.ObservationGrowth.elapsed_uncons]

theorem event_bound (word n d : Nat) (present : d∈events word n) : d≤9 := by
  induction n generalizing word with
  | zero => simp [events] at present
  | succ n ih =>
    rcases List.mem_cons.mp present with first|after
    · rw [first]
      exact delay_le _
    · exact ih (reset word) after

/-- The exhaustive numerical search supplies a width, at most 26, at
which each dangerous word has no starting state. This declaration
records the exact finite proposition still to be kernel-certified. -/
def NineBarrier : Prop := ∀ ds : List Nat, ds.length=9 → 79≤ds.sum →
  (∀ d, d∈ds → d≤9) → ∃ w, 7≤w ∧ w≤26 ∧
    ∀ a : Fin (2^w), ¬supports w a.val ds

theorem nine_ten_of_uniform (upperNine : ∀ a, elapsed a 9≤78) :
    maximum 9=78 ∧ maximum 10=87 := by
  have c9 : elapsed 654855055012659 9=78 := by decide +kernel
  have c10 : elapsed 6229368305319923 10=87 := by decide +kernel
  have nine_hi : maximum 9≤78 := upperNine (witness 9)
  have low9 := upper 654855055012659 9
  have low10 := upper 6229368305319923 10
  have joined := subadditive 9 1
  have first := first_three.1
  change maximum 10≤maximum 9+maximum 1 at joined
  omega

theorem nine_ten (barrier : NineBarrier) : maximum 9=78 ∧ maximum 10=87 := by
  apply nine_ten_of_uniform
  intro a
  by_cases small : elapsed a 9≤78
  · exact small
  · let ds := events a 9
    have long : 79≤ds.sum := by
      rw [show ds.sum=elapsed a 9 from event_sum _ _]
      omega
    obtain ⟨w,wide,_,impossible⟩ := barrier ds (event_length _ _) long
      (fun d hd => event_bound a 9 d hd)
    exact False.elim (impossible ⟨a%2^w,Nat.mod_lt _ (Nat.two_pow_pos _)⟩ (projected_events w wide a 9))

#print axioms finite_edge
#print axioms supports
#print axioms projected_events
#print axioms event_length
#print axioms event_sum
#print axioms event_bound
#print axioms NineBarrier
#print axioms nine_ten_of_uniform
#print axioms nine_ten
end W51.ResetLanguage
