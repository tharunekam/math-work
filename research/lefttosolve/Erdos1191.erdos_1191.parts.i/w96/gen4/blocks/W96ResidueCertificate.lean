import FormalConjecturesUtil
import Mathlib.Data.List.Nodup
import Init.Data.Nat.Bitwise.Lemmas

/-! A Sidon certificate with independent checks for the residues of a positive gap. -/

namespace W96ResidueCertificate

/-- Keep one bit for each normalized gap already encountered. -/
def fresh : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: xs, bits =>
      if bits.testBit x then false else fresh xs (bits ||| (1 <<< x))

private theorem fresh_sound (xs : List ℕ) (bits : ℕ) (h : fresh xs bits = true) :
    xs.Nodup ∧ ∀ x ∈ xs, bits.testBit x = false := by
  induction xs generalizing bits with
  | nil => simp
  | cons x xs ih =>
    cases hx : bits.testBit x with
    | true => simp [fresh, hx] at h
    | false =>
      have tail : fresh xs (bits ||| (1 <<< x)) = true := by
        simp [fresh, hx] at h
        exact h
      obtain ⟨hn, zeros⟩ := ih _ tail
      have novel : x ∉ xs := by
        intro mem
        have bad := zeros x mem
        simp [Nat.testBit_or, Nat.testBit_shiftLeft] at bad
      refine ⟨List.nodup_cons.mpr ⟨novel, hn⟩, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · have hz := zeros y hy
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at hz
        exact hz.1

/-- For residue `r`, only one bucket can provide a partner for each lower mark. -/
def edges (m : ℕ) (bucket : ℕ → List ℕ) (marks : List ℕ) (r : ℕ) : List (ℕ × ℕ) :=
  marks.flatMap fun a =>
    ((bucket ((a + r) % m)).filter fun b => decide (a < b)).map (Prod.mk a)

private def label (m : ℕ) (p : ℕ × ℕ) : ℕ := (p.2 - p.1) / m

/-- Each residue can be verified in its own theorem with independent working memory. -/
def check (m : ℕ) (bucket : ℕ → List ℕ) (marks : List ℕ) (r : ℕ) : Bool :=
  fresh ((edges m bucket marks r).map (label m)) 0

private theorem edge_mem {m : ℕ} {bucket : ℕ → List ℕ} {marks : List ℕ}
    (cover : ∀ x ∈ marks, x ∈ bucket (x % m)) {a b : ℕ}
    (ha : a ∈ marks) (hb : b ∈ marks) (hab : a < b) :
    (a,b) ∈ edges m bucket marks ((b - a) % m) := by
  have i : (a + (b - a) % m) % m = b % m := by
    rw [Nat.add_mod_mod, show a + (b - a) = b by omega]
  apply List.mem_flatMap.mpr
  refine ⟨a, ha, List.mem_map.mpr ⟨b, ?_, rfl⟩⟩
  apply List.mem_filter.mpr
  constructor
  · rw [i]
    exact cover b hb
  · exact decide_eq_true hab

/-- A covering bucket table and a passing check at every residue imply the exact
natural-number Sidon predicate. Extra candidates in a bucket can be rejected
by the check and do not affect the soundness argument. -/
theorem sidon_of_checks {m : ℕ} (hm : 0 < m) (bucket : ℕ → List ℕ)
    (marks : List ℕ) (cover : ∀ x ∈ marks, x ∈ bucket (x % m))
    (pass : ∀ r : Fin m, check m bucket marks r.val = true) :
    IsSidon {x : ℕ | x ∈ marks} := by
  have unique {a b c d : ℕ} (ha : a ∈ marks) (hb : b ∈ marks)
      (hc : c ∈ marks) (hd : d ∈ marks) (hab : a < b) (hcd : c < d)
      (eqn : b - a = d - c) : (a,b) = (c,d) := by
    let r : Fin m := ⟨(b-a) % m, Nat.mod_lt _ hm⟩
    have hn := (fresh_sound _ _ (pass r)).1
    have inj := (List.nodup_map_iff_inj_on (List.Nodup.of_map (label m) hn)).mp hn
    have ea : (a,b) ∈ edges m bucket marks r.val := edge_mem cover ha hb hab
    have ec : (c,d) ∈ edges m bucket marks r.val := by
      change (c,d) ∈ edges m bucket marks ((b-a)%m)
      rw [eqn]
      exact edge_mem cover hc hd hcd
    apply inj _ ea _ ec
    exact congrArg (fun y : ℕ => y / m) eqn
  intro a ha b hb c hc d hd he
  rcases lt_trichotomy a b with h | h | h
  · have pair := unique ha hb hd hc h (show d < c by omega) (by omega)
    exact Or.inr ⟨congrArg Prod.fst pair, (congrArg Prod.snd pair).symm⟩
  · exact Or.inl ⟨h, by omega⟩
  · have pair := unique hb ha hc hd h (show c < d by omega) (by omega)
    exact Or.inr ⟨congrArg Prod.snd pair, (congrArg Prod.fst pair).symm⟩

end W96ResidueCertificate
