import DyadicSwap

namespace Rule30Corridor

def phaseValue {V : Type} (u v : V) : Bool → V
  | false => u
  | true => v

theorem phaseValue_injective {V : Type} {u v : V} (ne : u≠v) {a b : Bool}
    (h : phaseValue u v a=phaseValue u v b) : a=b := by
  cases a <;> cases b
  · rfl
  · exact False.elim (ne h)
  · exact False.elim (ne h.symm)
  · rfl

/-- A second swap length creates all four equal-length transitions on the two phases. -/
theorem phase_block_steps {V : Type} {E : V → V → Prop}
    (J : V → V) (sym : ∀a b, E a b → E (J a) (J b)) (u : V) (inv : J (J u)=u)
    {e f : Nat} (lt : e<f) (short : Walk E (2^e) u (J u))
    (long : Walk E (2^f) u (J u)) (a b : Bool) :
    Walk E (2^f) (phaseValue u (J u) a) (phaseValue u (J u) b) := by
  have back := short.mapped J sym
  rw [inv] at back
  have loop := (short.twice back).loop_later f (by omega)
  cases a <;> cases b
  · exact loop
  · exact long
  · simpa only [inv] using long.mapped J sym
  · exact loop.mapped J sym

def internalBits {n : Nat} (w : Fin n → Bool) : Nat → Bool
  | 0 => false
  | k+1 => if h : k<n then w ⟨k,h⟩ else true

/-- The n interior inputs are independently recoverable at equal time blocks,
with the two temporal endpoints fixed. Distinct codes therefore force distinct
underlying vertex paths; the counted objects are sampled vertices, not proofs. -/
theorem embedded_block_words {V : Type} {E : V → V → Prop}
    (J : V → V) (sym : ∀a b, E a b → E (J a) (J b)) (u : V) (inv : J (J u)=u)
    (distinct : u≠J u) {e f : Nat} (lt : e<f) (short : Walk E (2^e) u (J u))
    (long : Walk E (2^f) u (J u)) (n : Nat) :
    ∃F : (Fin n→Bool) → Nat → V,
      (∀x y, F x=F y → x=y) ∧
      ∀w, F w 0=u ∧ F w (n+1)=J u ∧
        (∀i : Fin n, F w (i.val+1)=phaseValue u (J u) (w i)) ∧
        ∀s, Walk E (2^f) (F w s) (F w (s+1)) := by
  let F := fun (w : Fin n→Bool) (i : Nat)=>phaseValue u (J u) (internalBits w i)
  have recover (w : Fin n→Bool) (i : Fin n) : F w (i.val+1)=phaseValue u (J u) (w i) := by
    simp [F,internalBits,i.isLt]
  refine ⟨F,?_,?_⟩
  · intro x y eq
    funext i
    apply phaseValue_injective distinct
    exact (recover x i).symm.trans ((congrFun eq (i.val+1)).trans (recover y i))
  · intro w
    refine ⟨rfl,?_,recover w,?_⟩
    · simp [F,internalBits,phaseValue]
    · intro s
      exact phase_block_steps J sym u inv lt short long _ _

end Rule30Corridor
#print axioms Rule30Corridor.phaseValue_injective
#print axioms Rule30Corridor.phase_block_steps
#print axioms Rule30Corridor.embedded_block_words
