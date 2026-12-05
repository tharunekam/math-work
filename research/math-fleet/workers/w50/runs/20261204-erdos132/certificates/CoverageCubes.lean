module
public import CoverageCore
public section

/-! Four-way branches test colours of individual new edges. A leaf proves its
embedding using only the coordinates assigned on the path. -/
namespace Erdos132.Coverage.Cubes
open Erdos132.Coverage

@[expose] def graphWith {α : Type} (n parent : Nat) (old : Fin 4 → α)
    (new : Fin n → α) (i j : Fin (n+1)) : α :=
  Fin.lastCases (Fin.lastCases (old 0) new j)
    (fun a => Fin.lastCases (new a) (fun b => old (packed n parent (lower a b) (upper a b))) j) i

abbrev Partial (n : Nat) := Fin n → Option (Fin 4)

@[expose] def Extends {n : Nat} (known : Partial n) (actual : Fin n → Fin 4) : Prop :=
  ∀ i c, known i = some c → actual i = c

@[expose] def assign {n : Nat} (known : Partial n) (i : Fin n) (c : Fin 4) : Partial n :=
  fun j => if j=i then some c else known j

private theorem extends_assign {n : Nat} {known : Partial n} {actual : Fin n → Fin 4}
    (h : Extends known actual) (i : Fin n) : Extends (assign known i (actual i)) actual := by
  intro j c hc
  by_cases eq : j=i
  · subst j; simpa [assign] using hc
  · exact h j c (by simpa [assign, eq] using hc)

theorem graph_agrees {n parent : Nat} {known : Partial n} {actual : Fin n → Fin 4}
    (h : Extends known actual) (i j : Fin (n+1)) (c : Fin 4) :
    graphWith n parent some known i j = some c → graphWith n parent id actual i j = c := by
  refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j
  · simp [graphWith]
  · simpa only [graphWith, Fin.lastCases_last, Fin.lastCases_castSucc] using h b c
  · simpa only [graphWith, Fin.lastCases_last, Fin.lastCases_castSucc] using h a c
  · simp [graphWith]

@[expose] def PartialValid (m n parent small word : Nat) (known : Partial n) : Prop :=
  let f : Fin m → Fin (n+1) := site (Nat.zero_lt_succ n) word
  (∀ i j, f i = f j → i = j) ∧ (∀ i j, colour word i = colour word j → i = j) ∧
  (∀ i j : Fin m, i ≠ j → graphWith n parent some known (lower (f i) (f j)) (upper (f i) (f j)) =
    some (colour word (packed m small (lower i j) (upper i j))))

instance (m n parent small word : Nat) (known : Partial n) :
    Decidable (PartialValid m n parent small word known) := by unfold PartialValid; infer_instance

@[expose] def FullValid (m n parent small word : Nat) (actual : Fin n → Fin 4) : Prop :=
  let f : Fin m → Fin (n+1) := site (Nat.zero_lt_succ n) word
  (∀ i j, f i = f j → i = j) ∧ (∀ i j, colour word i = colour word j → i = j) ∧
  (∀ i j : Fin m, i ≠ j → graphWith n parent id actual (lower (f i) (f j)) (upper (f i) (f j)) =
    colour word (packed m small (lower i j) (upper i j)))

theorem fullValid {m n parent small word : Nat} {known : Partial n} {actual : Fin n → Fin 4}
    (h : PartialValid m n parent small word known) (e : Extends known actual) :
    FullValid m n parent small word actual :=
  ⟨h.1, h.2.1, fun i j ne => graph_agrees e _ _ _ (h.2.2 i j ne)⟩

inductive Tree (n : Nat) where
  | leaf (w : Nat)
  | branch (i : Fin n) (zero one two three : Tree n)

@[expose] def selected {k : Nat} (hk : 0 < k) (word : Nat) : Fin k :=
  ⟨(word % 65536) % k, Nat.mod_lt _ hk⟩

@[expose] def verify {n k : Nat} (hk : 0 < k) (sites codes : Fin k → Nat)
    (eligible : Fin k → Bool) (parent : Nat) (t : Tree n) (known : Partial n) : Bool :=
  match t with
  | .leaf w => eligible (selected hk w) && decide (PartialValid (sites (selected hk w)) n parent (codes (selected hk w)) w known)
  | .branch i a b c d =>
    (verify hk sites codes eligible parent a (assign known i 0) && verify hk sites codes eligible parent b (assign known i 1)) &&
    (verify hk sites codes eligible parent c (assign known i 2) && verify hk sites codes eligible parent d (assign known i 3))

@[expose] def Match {n k : Nat} (sites codes : Fin k → Nat) (eligible : Fin k → Bool) (parent : Nat)
    (actual : Fin n → Fin 4) : Prop :=
  ∃ j : Fin k, eligible j = true ∧ ∃ w, FullValid (sites j) n parent (codes j) w actual

private theorem four : ∀ c : Fin 4, c=0 ∨ c=1 ∨ c=2 ∨ c=3 := by decide

theorem sound {n k : Nat} (hk : 0 < k) (sites codes : Fin k → Nat) (eligible : Fin k → Bool)
    (parent : Nat) (t : Tree n) (known : Partial n) (actual : Fin n → Fin 4)
    (hv : verify hk sites codes eligible parent t known = true) (he : Extends known actual) :
    Match sites codes eligible parent actual := by
  induction t generalizing known with
  | leaf w =>
    obtain ⟨ok, cert⟩ := Bool.and_eq_true_iff.mp hv
    exact ⟨selected hk w, ok, w, fullValid (of_decide_eq_true cert) he⟩
  | branch i a b c d ha hb hc hd =>
    obtain ⟨ab, cd⟩ := Bool.and_eq_true_iff.mp hv
    obtain ⟨va, vb⟩ := Bool.and_eq_true_iff.mp ab
    obtain ⟨vc, vd⟩ := Bool.and_eq_true_iff.mp cd
    have extended := extends_assign he i
    rcases four (actual i) with z | o | tw | th
    · exact ha _ va (by simpa only [z] using extended)
    · exact hb _ vb (by simpa only [o] using extended)
    · exact hc _ vc (by simpa only [tw] using extended)
    · exact hd _ vd (by simpa only [th] using extended)

theorem covers {n k : Nat} (hk : 0 < k) (sites codes : Fin k → Nat) (eligible : Fin k → Bool)
    (parent : Nat) (t : Tree n) (hv : verify hk sites codes eligible parent t (fun _ => none) = true)
    (actual : Fin n → Fin 4) : Match sites codes eligible parent actual :=
  sound hk sites codes eligible parent t _ actual hv (by intro i c impossible; cases impossible)

end Erdos132.Coverage.Cubes

#print axioms Erdos132.Coverage.Cubes.fullValid
#print axioms Erdos132.Coverage.Cubes.covers
