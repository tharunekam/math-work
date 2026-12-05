prelude
import Init.Classical
import Init.Data.Bool

namespace W163.SignedTriples

variable {E C : Type _}

/-- The triples in one block occurring in the restriction have the same sign. -/
def Consistent (block : E → C) (sign : E → Bool) : Prop :=
  ∀ e f, block e = block f → sign e = sign f

/-- The signed coloring is constant on the restricted family of triples. -/
def Mono (block : E → C) (sign : E → Bool) (o : C → Bool) : Prop :=
  ∃ b : Bool, ∀ e, (o (block e) ^^ sign e) = b

abbrev Missed (block : E → C) := {c : C // ¬ ∃ e : E, block e = c}

private theorem xor_cancel (a b c : Bool) (h : (a ^^ b) = (a ^^ c)) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem xor_solve (a s b : Bool) (h : (a ^^ s) = b) : (b ^^ s) = a := by
  cases a <;> cases s <;> cases b <;> simp_all

theorem mono_consistent {block : E → C} {sign : E → Bool} {o : C → Bool}
    (h : Mono block sign o) : Consistent block sign := by
  cases h with
  | intro b hb =>
    intro e f he
    apply xor_cancel (o (block e))
    rw [hb e, he, hb f]

/-- Recover the orientation on a hit block from the common color and its sign.
An arbitrary free bit is supplied on each missed block. -/
noncomputable def extend (block : E → C) (sign : E → Bool) (b : Bool)
    (free : Missed block → Bool) (c : C) : Bool := by
  classical
  exact if h : ∃ e, block e = c then b ^^ sign h.choose else free ⟨c, h⟩

theorem extend_at (block : E → C) (sign : E → Bool) (h : Consistent block sign)
    (b : Bool) (free : Missed block → Bool) (e : E) :
    extend block sign b free (block e) = (b ^^ sign e) := by
  classical
  have hit : ∃ f, block f = block e := ⟨e, rfl⟩
  simp only [extend, dif_pos hit]
  rw [h _ _ hit.choose_spec]

theorem extend_mono (block : E → C) (sign : E → Bool) (h : Consistent block sign)
    (b : Bool) (free : Missed block → Bool) :
    Mono block sign (extend block sign b free) := by
  refine ⟨b, fun e => ?_⟩
  rw [extend_at block sign h]
  cases b <;> cases sign e <;> rfl

theorem exists_mono_iff (block : E → C) (sign : E → Bool) :
    (∃ o, Mono block sign o) ↔ Consistent block sign :=
  ⟨fun ⟨_, h⟩ => mono_consistent h,
   fun h => ⟨_, extend_mono block sign h false (fun _ => false)⟩⟩

#print axioms mono_consistent
#print axioms extend_at
#print axioms extend_mono
#print axioms exists_mono_iff

noncomputable def packOrientation (block : E → C) (sign : E → Bool) (e₀ : E)
    (o : {o : C → Bool // Mono block sign o}) : Bool × (Missed block → Bool) :=
  (o.val (block e₀) ^^ sign e₀, fun c => o.val c.val)

noncomputable def unpackOrientation (block : E → C) (sign : E → Bool)
    (h : Consistent block sign) (p : Bool × (Missed block → Bool)) :
    {o : C → Bool // Mono block sign o} :=
  ⟨extend block sign p.1 p.2, extend_mono block sign h p.1 p.2⟩

theorem unpack_pack (block : E → C) (sign : E → Bool) (e₀ : E)
    (h : Consistent block sign) (o : {o : C → Bool // Mono block sign o}) :
    unpackOrientation block sign h (packOrientation block sign e₀ o) = o := by
  apply Subtype.ext
  funext c
  cases o.property with
  | intro b hb =>
    change extend block sign (o.val (block e₀) ^^ sign e₀) (fun c => o.val c.val) c = o.val c
    cases Classical.em (∃ e, block e = c) with
    | inl hc =>
      cases hc with
      | intro e he =>
        cases he
        rw [extend_at block sign h, hb e₀]
        exact xor_solve _ _ _ (hb e)
    | inr hc => simp [extend, hc]

private theorem prod_ext {A B : Type _} {x y : A × B} (h : x.1 = y.1) (k : x.2 = y.2) :
    x = y := by
  cases x
  cases y
  cases h
  cases k
  rfl

theorem pack_unpack (block : E → C) (sign : E → Bool) (e₀ : E)
    (h : Consistent block sign) (p : Bool × (Missed block → Bool)) :
    packOrientation block sign e₀ (unpackOrientation block sign h p) = p := by
  cases p with
  | mk b free =>
    apply prod_ext
    · change (extend block sign b free (block e₀) ^^ sign e₀) = b
      rw [extend_at block sign h]
      cases b <;> cases sign e₀ <;> rfl
    · funext c
      change extend block sign b free c.val = free c
      simp [extend, c.property]

#print axioms unpack_pack
#print axioms pack_unpack

end W163.SignedTriples
