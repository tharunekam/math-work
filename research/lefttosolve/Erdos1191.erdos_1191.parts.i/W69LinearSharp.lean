import W69LinearPadded
import W69CubicDensity

/-! # A canonical linear digit language attaining quadratic growth -/

namespace W69LinearSharp

open W69Grammar (zeros wrap pair body word)
open W69Cubic (mark)

private inductive State where
  | start | outer | middle
  deriving DecidableEq

private instance : Fintype State where
  elems := {.start, .outer, .middle}
  complete s := by cases s <;> decide

private inductive Rule where
  | start | outerLoop | innerLoop | enter
  deriving DecidableEq

private instance : Fintype Rule where
  elems := {.start, .outerLoop, .innerLoop, .enter}
  complete r := by cases r <;> decide

private def encode (w : List ℕ) : List (Fin 3) :=
  w.map (fun d => ⟨d % 3, Nat.mod_lt _ (by decide)⟩)

private def grammar : W69Linear.Grammar State Unit Rule 3 where
  start := .start
  terminalLhs _ := .middle
  terminalWord _ := [1]
  lhs
    | .start => .start
    | .outerLoop | .enter => .outer
    | .innerLoop => .middle
  child
    | .start | .outerLoop => .outer
    | .innerLoop | .enter => .middle
  pre
    | .start => [1]
    | .outerLoop | .innerLoop => encode (zeros 1)
    | .enter => [1,1,1]
  post
    | .start => []
    | .outerLoop | .innerLoop => encode (zeros 1)
    | .enter => [1]

private def meaning : State → List (Fin 3) → Prop
  | .start, w => ∃ a b, w = encode (word a b 0)
  | .outer, w => ∃ a b, w = encode (wrap a (body b 0))
  | .middle, w => ∃ b, w = encode (pair b)

private theorem wrap_next (a : ℕ) (u : List ℕ) :
    encode (wrap (a+1) u) = encode (zeros 1) ++ encode (wrap a u) ++ encode (zeros 1) := by
  have zadd (i j : ℕ) : zeros (i+j) = zeros i ++ zeros j := by
    unfold zeros
    rw [Nat.mul_add, List.replicate_add]
  have zl : zeros (a+1) = zeros 1 ++ zeros a := by
    rw [Nat.add_comm a 1]
    exact zadd 1 a
  change encode (zeros (a+1) ++ u ++ zeros (a+1)) = _
  calc
    _ = encode ((zeros 1 ++ zeros a) ++ u ++ (zeros a ++ zeros 1)) :=
      congrArg encode (congrArg₂ (fun l r => l ++ u ++ r) zl (zadd a 1))
    _ = _ := by simp [encode, wrap, List.append_assoc]

private theorem sound {v w} (h : W69Linear.Generates grammar v w) : meaning v w := by
  induction h with
  | terminal t => exact ⟨0, rfl⟩
  | wrap r _ ih =>
    cases r with
    | start =>
      obtain ⟨a,b,rfl⟩ := ih
      exact ⟨a,b,by simp [grammar, word, encode]⟩
    | outerLoop =>
      obtain ⟨a,b,rfl⟩ := ih
      exact ⟨a+1,b,(wrap_next a _).symm⟩
    | innerLoop =>
      obtain ⟨b,rfl⟩ := ih
      exact ⟨b+1,(wrap_next b [1]).symm⟩
    | enter =>
      obtain ⟨b,rfl⟩ := ih
      exact ⟨0,b,by simp [grammar, body, wrap, zeros, pair, encode, List.append_assoc]⟩

private theorem complete (a b : ℕ) :
    W69Linear.Generates grammar .start (encode (word a b 0)) := by
  have inner : W69Linear.Generates grammar .middle (encode (pair b)) := by
    induction b with
    | zero => exact W69Linear.Generates.terminal (G := grammar) ()
    | succ b ih =>
      change W69Linear.Generates grammar _ (encode (wrap (b+1) [1]))
      rw [wrap_next]
      exact W69Linear.Generates.wrap (G := grammar) .innerLoop ih
  have outer : W69Linear.Generates grammar .outer (encode (wrap a (body b 0))) := by
    induction a with
    | zero =>
      simpa [grammar, body, wrap, zeros, pair, encode, List.append_assoc] using
        W69Linear.Generates.wrap (G := grammar) .enter inner
    | succ a ih =>
      rw [wrap_next]
      exact W69Linear.Generates.wrap (G := grammar) .outerLoop ih
  simpa [grammar, word, encode] using W69Linear.Generates.wrap (G := grammar) .start outer

/-- The ternary family obtained by fixing the third parameter of the cubic example. -/
def family : Set ℕ := {x | ∃ a b, x = mark a b 0}

theorem family_isSidon : IsSidon family := by
  apply Set.IsSidon.subset W69Cubic.family_isSidon
  rintro x ⟨a,b,rfl⟩
  exact ⟨a,b,0,rfl⟩

private theorem canonical (a b : ℕ) :
    W69Padded.canonical 3 (by decide) (mark a b 0) = encode (word a b 0) := by
  unfold W69Padded.canonical encode
  rw [W69Cubic.canonical_digits]

private theorem mark_pos (a b : ℕ) : 0 < mark a b 0 := by
  rw [W69Cubic.mark_eq]
  positivity

/-- The example is recognized by a finite linear grammar in canonical base three. -/
theorem recognized : ∃ (V T R : Type) (_ : Fintype V) (_ : Fintype T) (_ : Fintype R)
    (G : W69Linear.Grammar V T R 3), ∀ w, W69Linear.Generates G G.start w ↔
      ∃ x ∈ family, 0 < x ∧ w = W69Padded.canonical 3 (by decide) x := by
  refine ⟨State, Unit, Rule, inferInstance, inferInstance, inferInstance, grammar, fun w => ?_⟩
  constructor
  · intro h
    obtain ⟨a,b,rfl⟩ := sound h
    exact ⟨mark a b 0, ⟨a,b,rfl⟩, mark_pos a b, (canonical _ _).symm⟩
  · rintro ⟨x,hx,_,hw⟩
    obtain ⟨a,b,hab⟩ : ∃ a b, x = mark a b 0 := hx
    rw [hw, hab, canonical]
    exact complete a b

/-- At these cutoffs the set contains an entire square of distinct marks. -/
theorem quadratic_lower (t : ℕ) :
    (t+1)^2 ≤ (family ∩ Set.Icc 1 (3^(24*t+6)-1)).ncard := by
  let f (p : ℕ × ℕ) := mark p.1 p.2 0
  have inj : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    have eq : word a b 0 = word c d 0 :=
      (W69Cubic.canonical_digits a b 0).symm.trans
        ((congrArg (fun x => (Nat.digits 3 x).reverse) h).trans (W69Cubic.canonical_digits c d 0))
    have he : (a,b,0) = (c,d,0) := W69Grammar.word_injective eq
    exact congrArg (fun p : ℕ × ℕ × ℕ => (p.1,p.2.1)) he
  let F := (Finset.range (t+1) ×ˢ Finset.range (t+1)).image f
  have card : F.card = (t+1)^2 := by simp [F, Finset.card_image_of_injective _ inj, pow_two]
  have sub : (F : Set ℕ) ⊆ family ∩ Set.Icc 1 (3^(24*t+6)-1) := by
    intro x hx
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    have hlt := (W69Cubic.mark_lt_cutoff a b 0 (2*t)).mpr (by omega)
    rw [show 12*(2*t)+6 = 24*t+6 by omega] at hlt
    change mark a b 0 ∈ family ∧ 1 ≤ mark a b 0 ∧ mark a b 0 ≤ _
    exact ⟨⟨a,b,rfl⟩, Nat.succ_le_of_lt (mark_pos a b), by omega⟩
  rw [← card, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard sub ((Set.finite_Icc _ _).subset Set.inter_subset_right)

end W69LinearSharp
