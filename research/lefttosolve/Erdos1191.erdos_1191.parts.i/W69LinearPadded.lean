import W69LinearUnits
import W69Padded

/-! # Quadratic cumulative counting for canonical linear-grammar Sidon sets -/

namespace W69Linear

open W69CNF (value)

private def padded {V T R b} (G : Grammar V T R b) (z : Fin b) :
    Grammar (Option V) T (R ⊕ Bool) b where
  start := none
  terminalLhs := fun t => some (G.terminalLhs t)
  terminalWord := G.terminalWord
  lhs
    | .inl r => some (G.lhs r)
    | .inr _ => none
  child
    | .inl r => some (G.child r)
    | .inr false => some G.start
    | .inr true => none
  pre
    | .inl r => G.pre r
    | .inr false => []
    | .inr true => [z]
  post
    | .inl r => G.post r
    | .inr _ => []

private def meaning {V T R b} (G : Grammar V T R b) (z : Fin b) :
    Option V → List (Fin b) → Prop
  | some v, w => Generates G v w
  | none, w => ∃ k u, w = List.replicate k z ++ u ∧ Generates G G.start u

private theorem sound {V T R b} {G : Grammar V T R b} {z : Fin b} {v w}
    (h : Generates (padded G z) v w) : meaning G z v w := by
  induction h with
  | terminal t => exact Generates.terminal t
  | wrap r _ ih =>
    rcases r with r | tag
    · exact Generates.wrap r ih
    · cases tag with
      | false => exact ⟨0, _, by simp [padded], ih⟩
      | true =>
        obtain ⟨k,u,rfl,hu⟩ := ih
        exact ⟨k+1,u,by simp [padded, List.replicate_succ],hu⟩

private theorem embed {V T R b} {G : Grammar V T R b} (z : Fin b) {v w}
    (h : Generates G v w) : Generates (padded G z) (some v) w := by
  induction h with
  | terminal t => exact Generates.terminal (G := padded G z) t
  | wrap r _ ih => exact Generates.wrap (G := padded G z) (Sum.inl r) ih

private theorem complete {V T R b} {G : Grammar V T R b} (z : Fin b) {w}
    (h : Generates G G.start w) (k : ℕ) :
    Generates (padded G z) none (List.replicate k z ++ w) := by
  induction k with
  | zero =>
    simpa [padded] using (Generates.wrap (G := padded G z) (.inr false) (embed z h))
  | succ k ih =>
    simpa [padded, List.replicate_succ] using
      (Generates.wrap (G := padded G z) (.inr true) ih)

private theorem pad_value {b : ℕ} (z : Fin b) (hz : z.val = 0) (k : ℕ) (w : List (Fin b)) :
    value (List.replicate k z ++ w) = value w := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, value, hz, ih]

private theorem padded_values {V T R b} (hb : 2 ≤ b) (G : Grammar V T R b) (A : Set ℕ)
    (z : Fin b) (hz : z.val = 0) (recognizes : ∀ w, Generates G G.start w ↔
      ∃ x ∈ A, 0 < x ∧ w = W69Padded.canonical b hb x) (n : ℕ) :
    values (padded G z) n = A ∩ Set.Icc 1 (b^n-1) := by
  ext x
  constructor
  · rintro ⟨w,hw,hlen,rfl⟩
    obtain ⟨k,u,rfl,hu⟩ := sound hw
    obtain ⟨x,hA,hx,rfl⟩ := (recognizes _).mp hu
    rw [pad_value z hz, W69Padded.canonical_value]
    simp only [List.length_append, List.length_replicate, W69Padded.canonical_length] at hlen
    have hlt := (Nat.digits_length_le_iff (b := b) (k := n) (by omega) x).mp (by omega)
    exact ⟨hA,hx,by omega⟩
  · rintro ⟨hA,hx,hxn⟩
    have hpos : 0 < b^n := pow_pos (by omega) _
    have hlt : x < b^n := by omega
    let u := W69Padded.canonical b hb x
    have hl : u.length ≤ n := by
      rw [show u = W69Padded.canonical b hb x by rfl, W69Padded.canonical_length]
      exact (Nat.digits_length_le_iff (by omega) _).mpr hlt
    let k := n-u.length
    refine ⟨List.replicate k z ++ u, complete z ((recognizes _).mpr ⟨x,hA,hx,rfl⟩) k, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate]
      dsimp [k]
      omega
    · rw [pad_value z hz]
      exact W69Padded.canonical_value _ _ _

/-- For an arbitrary finite linear grammar recognizing the canonical digits
of a Sidon set, its entire counting function is quadratic in the digit length. -/
theorem canonical_linear_sidon {V T R : Type*} [Fintype V] [Fintype T] [Fintype R]
    {b : ℕ} (hb : 2 ≤ b) (G : Grammar V T R b) (A : Set ℕ) (hs : IsSidon A)
    (recognizes : ∀ w, Generates G G.start w ↔
      ∃ x ∈ A, 0 < x ∧ w = W69Padded.canonical b hb x) :
    ∃ K : ℕ, ∀ n : ℕ, (A ∩ Set.Icc 1 (b^n-1)).ncard ≤ K*(n+1)^2 := by
  let z : Fin b := ⟨0, by omega⟩
  let a := Fintype.card (Option V) * Fintype.card T
  let c := Fintype.card (Option V) * Fintype.card (R ⊕ Bool)
  refine ⟨1+a+c, fun n => ?_⟩
  have h := padded_values hb G A z rfl recognizes n
  have sid : IsSidon (values (padded G z) n) := by
    rw [h]
    exact Set.IsSidon.subset hs Set.inter_subset_left
  rw [← h]
  apply (cardinal_bound (padded G z) n sid).2.trans
  change 1+a*(n+1)+c*(n+1)^2 ≤ (1+a+c)*(n+1)^2
  have ht : n+1 ≤ (n+1)^2 := by nlinarith
  have ho : 1 ≤ (n+1)^2 := by nlinarith
  nlinarith only [ho, Nat.mul_le_mul_left a ht]

end W69Linear
