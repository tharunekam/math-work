import W69CNFDefs
import W69Circuit

/-! # A quadratic bound for the digit values of a linear grammar -/

namespace W69Linear

open W69CNF (value value_join)

/-- A linear grammar with terminal rules and rules that wrap one nonterminal
in fixed words. Either fixed word may be empty. -/
structure Grammar (V T R : Type*) (b : ℕ) where
  start : V
  terminalLhs : T → V
  terminalWord : T → List (Fin b)
  lhs : R → V
  child : R → V
  pre : R → List (Fin b)
  post : R → List (Fin b)

inductive Generates {V T R : Type*} {b : ℕ} (G : Grammar V T R b) :
    V → List (Fin b) → Prop
  | terminal (t : T) : Generates G (G.terminalLhs t) (G.terminalWord t)
  | wrap (r : R) {u} (hu : Generates G (G.child r) u) :
      Generates G (G.lhs r) (G.pre r ++ u ++ G.post r)

/-- Values at a fixed word length, including words with leading zeros. -/
def values {V T R : Type*} {b : ℕ} (G : Grammar V T R b) (n : ℕ) : Set ℕ :=
  {z | ∃ w, Generates G G.start w ∧ w.length = n ∧ value w = z}

private inductive Node (V : Type*)
  | entry (v : V) (len off : ℕ)
  | zero

private def support {V T R b} (G : Grammar V T R b) (n : ℕ) : Node V → Set ℕ
  | .entry v len off => {z | len + off ≤ n ∧ ∃ w, Generates G v w ∧
      w.length = len ∧ value w * b ^ off = z}
  | .zero => {0}

private def rank {V} : Node V → ℕ
  | .entry _ len _ => len + 1
  | .zero => 0

private abbrev Wire (T R : Type*) (n : ℕ) :=
  T × Fin (n+1) ⊕ R × Fin (n+1) × Fin (n+1)

private def src {V T R b n} (G : Grammar V T R b) : Wire T R n → Node V
  | .inl _ => .zero
  | .inr (r,m,o) => .entry (G.child r) m.val ((G.post r).length + o.val)

private def dest {V T R b n} (G : Grammar V T R b) : Wire T R n → Node V
  | .inl (t,o) => .entry (G.terminalLhs t) (G.terminalWord t).length o.val
  | .inr (r,m,o) => .entry (G.lhs r) ((G.pre r).length + m.val + (G.post r).length) o.val

private def shift {V T R b n} (G : Grammar V T R b) : Wire T R n → ℕ
  | .inl (t,o) => value (G.terminalWord t) * b ^ o.val
  | .inr (r,m,o) => value (G.pre r) * b ^ (m.val + (G.post r).length + o.val) +
      value (G.post r) * b ^ o.val

private def allowed {V T R b n} (G : Grammar V T R b) : Wire T R n → Prop
  | .inl (t,o) => (G.terminalWord t).length + o.val ≤ n
  | .inr (r,m,o) => (G.pre r).length + m.val + (G.post r).length + o.val ≤ n

private theorem wrap_value {b : ℕ} (p u s : List (Fin b)) (o : ℕ) :
    value u * b ^ (s.length + o) +
        (value p * b ^ (u.length + s.length + o) + value s * b ^ o) =
      value (p ++ u ++ s) * b ^ o := by
  simp only [value_join, List.length_append, pow_add]
  ring

/-- A Sidon output at one length has at most quadratically many values.
The two explicit coefficients are the numbers of terminal and wrapping rules. -/
theorem cardinal_bound_of_proper {V T R : Type*} [Fintype T] [Fintype R] {b : ℕ}
    (G : Grammar V T R b) (proper : ∀ r, 0 < (G.pre r).length + (G.post r).length)
    (n : ℕ) (hs : IsSidon (values G n)) :
    (values G n).Finite ∧ (values G n).ncard ≤
      1 + Fintype.card T * (n+1) + Fintype.card R * (n+1)^2 := by
  classical
  by_cases small : (values G n).Subsingleton
  · have hc := (Set.ncard_le_one small.finite).2 (fun _ hx _ hy => small hx hy)
    exact ⟨small.finite, hc.trans (by omega)⟩
  let E := Finset.univ.filter (allowed G : Wire T R n → Prop)
  let root : Node V := .entry G.start n 0
  have rootEq : support G n root = values G n := by
    ext z
    simp [root, support, values]
  obtain ⟨hf, hc⟩ := W69Circuit.ncard_le_wires E (src G) (dest G) (shift G) rank
      (support G n) root (rootEq.symm ▸ hs) (rootEq.symm ▸ small) (by
    intro e he
    rcases e with ⟨t,o⟩ | ⟨r,m,o⟩
    · simp [src, dest, rank]
    · simp only [src, dest, rank]
      have h := proper r
      omega) (by
    intro e he z hz
    have hr := (Finset.mem_filter.mp he).2
    rcases e with ⟨t,o⟩ | ⟨r,m,o⟩
    · change z = 0 at hz
      subst z
      exact ⟨hr, G.terminalWord t, Generates.terminal t, rfl, by simp [shift]⟩
    · obtain ⟨_,u,hu,hl,rfl⟩ := hz
      refine ⟨hr, _, Generates.wrap r hu, by simp [hl, Nat.add_assoc], ?_⟩
      simpa only [shift, hl] using (wrap_value (G.pre r) u (G.post r) o.val).symm) (by
    intro g hg z hz
    cases g with
    | zero => exact (hg (Set.subsingleton_singleton _)).elim
    | entry v len off =>
      obtain ⟨hn,w,hw,hl,rfl⟩ := hz
      cases hw with
      | terminal t =>
        let o : Fin (n+1) := ⟨off, by omega⟩
        let e : Wire T R n := .inl (t,o)
        refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          congrArg (fun k => Node.entry _ k off) hl, 0, rfl, ?_⟩
        · change (G.terminalWord t).length + off ≤ n
          omega
        · simp [e, shift, o]
      | @wrap r u hu =>
        have hlen : (G.pre r).length + u.length + (G.post r).length = len := by
          simpa only [List.length_append, Nat.add_assoc] using hl
        let m : Fin (n+1) := ⟨u.length, by omega⟩
        let o : Fin (n+1) := ⟨off, by omega⟩
        let e : Wire T R n := .inr (r,m,o)
        have he : e ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change (G.pre r).length + u.length + (G.post r).length + off ≤ n
          omega⟩
        refine ⟨e, he, congrArg (fun k => Node.entry _ k off) hlen,
          value u * b ^ ((G.post r).length + off), ⟨?_, u, hu, rfl, rfl⟩, ?_⟩
        · change u.length + ((G.post r).length + off) ≤ n
          omega
        · exact wrap_value (G.pre r) u (G.post r) off)
  rw [rootEq] at hf hc
  refine ⟨hf, hc.trans ((Finset.card_le_univ E).trans ?_)⟩
  simp only [Wire, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith

end W69Linear
