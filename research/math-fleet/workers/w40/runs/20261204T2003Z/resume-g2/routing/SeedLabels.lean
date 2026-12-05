import RowMeaning

/-! Initialize packed facts by matching an explicit finite list of wire labels. -/
namespace W40BitRoute

def selectLabel (base : Nat) : List Nat → List Bool → Nat
  | [], [] => base
  | p::ps, b::bs =>
    let next := if b then base &&& p else base ^^^ (base &&& p)
    selectLabel next ps bs
  | _, _ => 0

theorem selectLabel_bit {base i : Nat} (planes : List Nat) (bits : List Bool)
    (h : (selectLabel base planes bits).testBit i = true) :
    base.testBit i = true ∧ signature planes i = bits := by
  induction planes generalizing base bits with
  | nil =>
    cases bits with
    | nil => exact ⟨h,rfl⟩
    | cons b bs => simp [selectLabel] at h
  | cons p ps ih =>
    cases bits with
    | nil => simp [selectLabel] at h
    | cons b bs =>
      obtain ⟨start,tail⟩ := ih bs h
      have step : base.testBit i = true ∧ p.testBit i = b := by
        cases b <;> cases hb : base.testBit i <;> cases hp : p.testBit i <;>
          simp_all [Nat.testBit_and,Nat.testBit_xor]
      exact ⟨step.1,by simpa only [signature,List.map_cons,step.2,List.cons.injEq,true_and] using tail⟩

def initialFacts (base : Nat) (ps : List Nat) : List (List Bool) → Nat
  | [] => 0
  | a::as => selectLabel base ps a ||| initialFacts base ps as

theorem initial_valid (meaning : List Bool → Prop) (base : Nat) (ps : List Nat) (facts : List (List Bool))
    (h : ∀ f ∈ facts, meaning f) :
    Valid (At meaning ps) (initialFacts base ps facts) := by
  induction facts with
  | nil =>
    intro i impossible
    simp [initialFacts] at impossible
  | cons f fs ih =>
    apply valid_or _ (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)))
    intro i active
    have eq := (selectLabel_bit ps f active).2
    change meaning (signature ps i)
    rw [eq]
    exact h f (List.mem_cons_self ..)

def positions (loc : α → Nat) : List α → Nat
  | [] => 0
  | x::xs => (2 ^ loc x) ||| positions loc xs

theorem positions_has (loc : α → Nat) (xs : List α) (i : Nat)
    (h : (positions loc xs).testBit i = true) : ∃ x ∈ xs, loc x = i := by
  induction xs with
  | nil => simp [positions] at h
  | cons x xs ih =>
    simp only [positions,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with here | there
    · exact ⟨x,List.mem_cons_self ..,here⟩
    · obtain ⟨y,hy,e⟩ := ih there
      exact ⟨y,List.mem_cons_of_mem _ hy,e⟩

end W40BitRoute
#print axioms W40BitRoute.initial_valid
#print axioms W40BitRoute.positions_has
