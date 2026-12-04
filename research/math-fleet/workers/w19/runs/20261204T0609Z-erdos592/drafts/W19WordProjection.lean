import W19RunSemantics

/-! Direct reading of the nonempty runs of a projected word. The witness
is a sequence of alternately owned runs, each bounded by and attaining
the advertised maximum. The automaton accepts every such projection. -/
namespace W19PatternAutomaton

abbrev Letter := Nat × Nat
def pairRead (p : Array Nat) (lo hi : Nat) (s : Nat) : List Letter → Option Nat
  | [] => some s
  | (o,h)::xs => (pairStep p lo hi s o h).bind (fun t => pairRead p lo hi t xs)

theorem pairRead_append (p : Array Nat) (lo hi s : Nat) (u v : List Letter) :
    pairRead p lo hi s (u++v) = (pairRead p lo hi s u).bind (fun t => pairRead p lo hi t v) := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih =>
    rcases a with ⟨o,h⟩
    cases hh : pairStep p lo hi s o h <;> simp [pairRead,hh,ih]

def runWord (o : Nat) (xs : List Nat) : List Letter := xs.map (fun h => (o,h))

theorem read_same (p : Array Nat) {lo hi r cap : Nat} (hne : lo ≠ hi)
    (hc : p[r]? = some cap) (w : List Nat) (hw : ∀ h ∈ w, h ≤ cap) (hit : Bool) :
    pairRead p lo hi (codeAt r hit) (runWord (ownerAt lo hi r) w) =
      some (codeAt r (hit || w.any (· == cap))) := by
  induction w generalizing hit with
  | nil => simp [pairRead,runWord]
  | cons h w ih =>
    have h1 := point_same_run p hne hc (hw h (.head _)) hit
    change (pairStep p lo hi (codeAt r hit) (ownerAt lo hi r) h).bind _ = _
    rw [h1]
    simpa [List.any_cons,Bool.or_assoc] using ih (fun x hx => hw x (.tail _ hx)) (hit || h == cap)

def afterRuns : Nat → Nat
  | 0 => 0
  | r+1 => codeAt r true

theorem open_new_run (p : Array Nat) {lo hi r h cap : Nat} (hne : lo ≠ hi)
    (hc : p[r]? = some cap) (hh : h ≤ cap) :
    pairStep p lo hi (afterRuns r) (ownerAt lo hi r) h = some (codeAt r (h == cap)) := by
  cases r with
  | zero => simpa only [afterRuns,ownerAt,Nat.zero_mod,if_pos rfl] using point_first_run p (hi:=hi) hc hh
  | succ r => exact point_next_run p hne hc hh

theorem read_full_run (p : Array Nat) {lo hi r cap : Nat} (hne : lo ≠ hi)
    (hc : p[r]? = some cap) (w : List Nat) (hw : ∀ h ∈ w, h ≤ cap) (hit : cap ∈ w) :
    pairRead p lo hi (afterRuns r) (runWord (ownerAt lo hi r) w) = some (afterRuns (r+1)) := by
  cases w with
  | nil => simp at hit
  | cons h w =>
    have h0 := open_new_run p hne hc (hw h (.head _))
    change (pairStep p lo hi (afterRuns r) (ownerAt lo hi r) h).bind _ = _
    rw [h0]
    have lastHit : ((h == cap) || w.any (· == cap)) = true := by
      rcases List.mem_cons.mp hit with e | e
      · simp [e]
      · have he : w.any (· == cap) = true := List.any_eq_true.mpr ⟨cap,e,by simp⟩
        simp [he]
    simpa only [lastHit,afterRuns,Option.bind_some] using
      read_same p hne hc w (fun x hx => hw x (.tail _ hx)) (h == cap)

/-- Exact nonempty runs in order. Membership of the cap ensures every
run is nonempty; the pointwise bound and membership give its actual maximum. -/
inductive RunsAs (p : Array Nat) (lo hi : Nat) : Nat → List Letter → Prop
  | nil : RunsAs p lo hi 0 []
  | append {r cap : Nat} {u : List Letter} {w : List Nat} :
      RunsAs p lo hi r u → p[r]? = some cap → (∀ h ∈ w, h ≤ cap) → cap ∈ w →
      RunsAs p lo hi (r+1) (u ++ runWord (ownerAt lo hi r) w)

theorem RunsAs.reads {p : Array Nat} {lo hi r : Nat} {w : List Letter}
    (hne : lo ≠ hi) (hw : RunsAs p lo hi r w) :
    pairRead p lo hi 0 w = some (afterRuns r) := by
  induction hw with
  | nil => rfl
  | append hp hc hb hh ih =>
    rw [pairRead_append,ih,Option.bind_some]
    exact read_full_run p hne hc _ hb hh

end W19PatternAutomaton
