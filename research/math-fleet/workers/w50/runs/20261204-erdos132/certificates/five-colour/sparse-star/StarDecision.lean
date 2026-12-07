module
prelude
public import Init.Data.Array.Lemmas
public import Init.Data.List.Lemmas
public import Init.Data.Fin.Lemmas
public import Init.Data.Bool
public import Init.Data.Prod
public import Init.RCases
public section

namespace Erdos132.StarDecision

abbrev Cell := Fin 8 × Fin 5
abbrev Row := Fin 8 → Fin 5

@[expose] def Matches (cells : List Cell) (r : Row) : Prop :=
  ∀ e, e ∈ cells → r e.1=e.2

inductive Tree where
  | quota
  | useCube (id : Nat)
  | split (site : Fin 8) (zero one two three four : Tree)

@[expose] def subset (a b : List Cell) : Bool := a.all fun e => decide (e ∈ b)

/-- The search tests a choice of any still useful site. This remains sound even
when a certificate queries the same site twice. -/
@[expose] def check (bank : Array (List Cell)) (viable : List Cell → Bool)
    (p : List Cell) : Tree → Bool
  | .quota => !viable p
  | .useCube id => match bank[id]? with
    | none => false
    | some c => subset c p
  | .split site a b c d e =>
    (((check bank viable ((site,0)::p) a &&
       check bank viable ((site,1)::p) b) &&
       check bank viable ((site,2)::p) c) &&
       check bank viable ((site,3)::p) d) &&
       check bank viable ((site,4)::p) e

private theorem subset_sound {c p : List Cell} (h : subset c p=true)
    {r : Row} (agrees : Matches p r) : Matches c r := by
  intro e he
  have eq := List.all_eq_true.mp h e he
  exact agrees e (of_decide_eq_true eq)

private theorem add_observation {site : Fin 8} {v : Fin 5} {r : Row}
    {p : List Cell} (h : Matches p r) (picked : r site = v) : Matches ((site,v)::p) r := by
  intro e he
  rcases List.mem_cons.mp he with head | tail
  · subst e
    exact picked
  · exact h e tail

private theorem palette : ∀ c : Fin 5, c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 := by decide

/-- The only semantic assumption on the frequency computation is that prefixes
of a retained row pass its frequency test. All enumeration is checked in Lean. -/
theorem sound (bank : Array (List Cell)) (viable : List Cell → Bool) (r : Row)
    (admissible : ∀ q, Matches q r → viable q=true) (tree : Tree) (p : List Cell)
    (h : check bank viable p tree=true) (agrees : Matches p r) :
    ∃ (id : Nat) (c : List Cell), bank[id]? = some c ∧ Matches c r := by
  induction tree generalizing p with
  | quota =>
    have impossible := admissible p agrees
    simp [check,impossible] at h
  | useCube id =>
    cases entry : bank[id]? with
    | none => simp [check,entry] at h
    | some c =>
      refine ⟨id,c,entry,subset_sound ?_ agrees⟩
      simpa only [check,entry] using h
  | split site a b c d e ia ib ic id ie =>
    simp only [check,Bool.and_eq_true_iff] at h
    obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩ := h
    rcases palette (r site) with hv|hv|hv|hv|hv
    · exact ia _ ha (add_observation agrees hv)
    · exact ib _ hb (add_observation agrees hv)
    · exact ic _ hc (add_observation agrees hv)
    · exact id _ hd (add_observation agrees hv)
    · exact ie _ he (add_observation agrees hv)

theorem root (bank : Array (List Cell)) (viable : List Cell → Bool) (tree : Tree)
    (certified : check bank viable [] tree=true) (r : Row)
    (admissible : ∀ q, Matches q r → viable q=true) :
    ∃ (id : Nat) (c : List Cell), bank[id]? = some c ∧ Matches c r :=
  sound bank viable r admissible tree [] certified (by intro e h; cases h)

end Erdos132.StarDecision
#print axioms Erdos132.StarDecision.root
