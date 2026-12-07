import PaletteTransport

namespace EFL11.PaletteCheck
open EFL11.Cyclic

abbrev Entry := Block × Point

def pointOf (n : Nat) : Point := ⟨n % 11, Nat.mod_lt _ (by decide)⟩

def lab (labels : List Nat) (v : Point) : Point := pointOf (labels[v.val]?.getD 0)

def unlab (labels : List Nat) (v : Point) : Point := pointOf (labels.idxOf v.val)

def entries (blockOf : Nat → Block) : List Nat → List Nat → List Entry
  | [], _ => []
  | i :: is, cs => (blockOf i, pointOf (cs.headD 0)) :: entries blockOf is cs.tail

def system (blockOf : Nat → Block) (state : List Nat) : Finset Block :=
  (state.map blockOf).toFinset

theorem entry_blocks (blockOf : Nat → Block) (state colors : List Nat) :
    (entries blockOf state colors).map Prod.fst = state.map blockOf := by
  induction state generalizing colors with
  | nil => rfl
  | cons i rest ih => simp [entries, ih]

def partners (rows : List Entry) (labels : List Nat) (p : Entry) : Bool :=
  decide (∀ v : Point, v ∈ p.1 →
    let w := unlab labels (p.2 - lab labels v)
    v = w ∨ (rows.any fun q => decide (v ∈ q.1 ∧ w ∈ q.1)) = true)

def compatible (p q : Entry) : Bool :=
  decide (p.2 ≠ q.2 ∨ p.1 = q.1 ∨ ¬ (p.1 ∩ q.1).Nonempty)

def checkEntries (rows : List Entry) (labels : List Nat) : Bool :=
  decide (∀ v : Point, unlab labels (lab labels v) = v) &&
    (rows.all fun p => decide (p.1.card = 3)) &&
    (rows.all fun p => partners rows labels p) &&
    (rows.all fun p => rows.all (compatible p))

def codePalette (blockOf : Nat → Block) (state labels colors : List Nat) : Bool :=
  decide (state.length = colors.length ∧ labels.length = 11) &&
    checkEntries (entries blockOf state colors) labels

theorem codePalette_sound (blockOf : Nat → Block) (state labels colors : List Nat)
    (hc : codePalette blockOf state labels colors = true) :
    hasPalette (system blockOf state) := by
  let rows := entries blockOf state colors
  simp only [codePalette, Bool.and_eq_true] at hc
  have check : checkEntries rows labels = true := hc.2
  simp only [checkEntries, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at check
  obtain ⟨⟨⟨hinv, hcard⟩, hpartners⟩, hcompatible⟩ := check
  have inSystem {p : Entry} (hp : p ∈ rows) : p.1 ∈ system blockOf state := by
    apply List.mem_toFinset.mpr
    rw [← entry_blocks blockOf state colors]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  have represented (E : system blockOf state) : ∃ c : Point, (E.val, c) ∈ rows := by
    have h := List.mem_toFinset.mp E.property
    change E.val ∈ state.map blockOf at h
    rw [← entry_blocks blockOf state colors] at h
    obtain ⟨⟨K,c⟩, hk, e⟩ := List.mem_map.mp h
    change K = E.val at e
    exact ⟨c, by simpa only [e] using hk⟩
  classical
  let g : Block → Point := fun E => if h : E ∈ system blockOf state then
    Classical.choose (represented ⟨E,h⟩) else 0
  have selected (E : Block) (h : E ∈ system blockOf state) : (E,g E) ∈ rows := by
    simpa only [g, dif_pos h] using Classical.choose_spec (represented ⟨E,h⟩)
  refine ⟨lab labels, ?_, g, ?_, ?_⟩
  · intro v w eqn
    exact (hinv v).symm.trans ((congrArg (unlab labels) eqn).trans (hinv w))
  · intro E hE v hv w hw
    have h := hpartners (E,g E) (selected E hE)
    simp only [partners, decide_eq_true_eq, List.any_eq_true] at h
    have arg : g E - lab labels v = lab labels w := by rw [← hw]; abel
    have localH := h v hv
    change v = unlab labels (g E - lab labels v) ∨
      ∃ q ∈ rows, v ∈ q.1 ∧ unlab labels (g E - lab labels v) ∈ q.1 at localH
    rw [arg, hinv] at localH
    rcases localH with e | ⟨q,hq,hvw⟩
    · exact Or.inl e
    · exact Or.inr ⟨q.1, inSystem hq, (hcard q hq).ge, hvw.1, hvw.2⟩
  · intro E hE F hF ne meet
    have h := hcompatible (E,g E) (selected E hE) (F,g F) (selected F hF)
    change decide (g E ≠ g F ∨ E = F ∨ ¬ (E ∩ F).Nonempty) = true at h
    exact ((of_decide_eq_true h).resolve_right fun h' => h'.elim ne (fun hn => hn meet))

#print axioms codePalette_sound
end EFL11.PaletteCheck
