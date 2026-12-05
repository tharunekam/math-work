import Rule30FrontRadii

/-! Right-edge extension and the singleton's irreducibility under that operation.
Depth zero records the cell immediately left of the rightmost black cell. -/

namespace W51.EdgeExtension

abbrev Code := ℕ → Bool

def tick (a : Code) : Code
  | 0 => !(a 0)
  | 1 => !(a 1)
  | j + 2 => xor (a (j + 2)) (a (j + 1) || a j)

/-- Move the rightmost black one place right and put the complement of its
old left neighbor in its old position. -/
def extend (a : Code) : Code
  | 0 => !(a 0)
  | j + 1 => a j

def extendN : ℕ → Code → Code
  | 0, a => a
  | n + 1, a => extend (extendN n a)

theorem extend_injective : Function.Injective extend := by
  intro a b h
  funext j
  exact congrFun h (j + 1)

theorem tick_extend (a : Code) : tick (extend a) = extend (tick a) := by
  funext j
  cases j with
  | zero => rfl
  | succ j =>
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero =>
        change xor (a 1) (a 0 || !(a 0)) = !(a 1)
        cases a 0 <;> cases a 1 <;> rfl
      | succ j => rfl

theorem has_extension_iff (a : Code) :
    (∃ b, extend b = a) ↔ a 0 ≠ a 1 := by
  constructor
  · rintro ⟨b, rfl⟩
    change !(b 0) ≠ b 0
    cases b 0 <;> decide
  · intro h
    refine ⟨fun j => a (j + 1), ?_⟩
    funext j
    cases j with
    | zero =>
      change !(a 1) = a 0
      cases hv : a 0 <;> cases hw : a 1 <;> simp_all
    | succ j => rfl

/-- Every number of removable right-edge extensions is an orbit invariant. -/
theorem tick_extension_depth_iff (a : Code) (n : ℕ) :
    (∃ b, extendN n b = tick a) ↔ (∃ b, extendN n b = a) := by
  induction n generalizing a with
  | zero => exact ⟨fun _ => ⟨a, rfl⟩, fun _ => ⟨tick a, rfl⟩⟩
  | succ n ih =>
    constructor
    · rintro ⟨b, h⟩
      have hne := (has_extension_iff (tick a)).mp ⟨extendN n b, h⟩
      have hold : a 0 ≠ a 1 := by
        intro heq
        exact hne (congrArg Bool.not heq)
      obtain ⟨c, hc⟩ := (has_extension_iff a).mpr hold
      subst a
      change extend (extendN n b) = tick (extend c) at h
      rw [tick_extend] at h
      obtain ⟨b', hb'⟩ := (ih c).mp ⟨b, extend_injective h⟩
      exact ⟨b', congrArg extend hb'⟩
    · rintro ⟨b, rfl⟩
      obtain ⟨b', hb'⟩ := (ih (extendN n b)).mpr ⟨b, rfl⟩
      refine ⟨b', ?_⟩
      change extend (extendN n b') = tick (extend (extendN n b))
      rw [tick_extend, hb']

def edgeCode (row : ℤ → Bool) (R : ℤ) : Code :=
  fun j => row (R - (j : ℤ) - 1)

private theorem xor_one (a : Bool) : xor a true = !a := by
  cases a <;> rfl

/-- The physical update in a frame traveling with the black right edge. -/
theorem edgeCode_step (row : ℤ → Bool) (R : ℤ) (h : row R = true) :
    edgeCode (Rule30.step row) (R + 1) = tick (edgeCode row R) := by
  funext j
  have at_depth (k : ℕ) : edgeCode (Rule30.step row) (R + 1) k =
      xor (row (R - (k : ℤ) - 1)) (row (R - (k : ℤ)) || row (R - (k : ℤ) + 1)) := by
    unfold edgeCode Rule30.step
    rw [show R + 1 - (k : ℤ) - 1 = R - k by omega]
  rw [at_depth]
  cases j with
  | zero => simp [tick, edgeCode, h, xor_one]
  | succ j =>
    cases j with
    | zero => simp [tick, edgeCode, h, xor_one]
    | succ k =>
      change xor (row (R - ((k + 2 : ℕ) : ℤ) - 1))
        (row (R - ((k + 2 : ℕ) : ℤ)) || row (R - ((k + 2 : ℕ) : ℤ) + 1)) =
        xor (row (R - ((k + 2 : ℕ) : ℤ) - 1))
          (row (R - ((k + 1 : ℕ) : ℤ) - 1) || row (R - (k : ℤ) - 1))
      exact congrArg _ (congrArg₂ (fun u v : Bool => u || v)
        (congrArg row (by omega)) (congrArg row (by omega)))

def singletonCode (t : ℕ) := edgeCode (Rule30.state t) (t : ℤ)

theorem singletonCode_succ (t : ℕ) : singletonCode (t + 1) = tick (singletonCode t) := by
  exact edgeCode_step _ _ (W51.TwoFronts.right_edge t)

/-- Every actual singleton row has equal bits one and two sites behind
the right edge. It cannot have been obtained by an edge extension. -/
theorem singleton_irreducible (t : ℕ) : ¬ ∃ b, extend b = singletonCode t := by
  induction t with
  | zero =>
    rw [has_extension_iff]
    decide
  | succ t ih =>
    rw [singletonCode_succ]
    exact fun h => ih ((tick_extension_depth_iff (singletonCode t) 1).mp h)

#print axioms tick_extend
#print axioms has_extension_iff
#print axioms tick_extension_depth_iff
#print axioms edgeCode_step
#print axioms singleton_irreducible

end W51.EdgeExtension
