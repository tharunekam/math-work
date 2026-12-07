import NewtonMasks
import NewtonFrontier

namespace Rule30NewtonOrbit
open Rule30NewtonMasks (basis)
open Rule30NewtonEnvelope (maxOr envelope)

inductive Span (bound : Nat) : (Nat → Bool) → Prop where
  | zero : Span bound (fun _=>false)
  | bit (i : Nat) (h : i≤bound) : Span bound (basis i)
  | add {f g : Nat→Bool} (hf : Span bound f) (hg : Span bound g) :
      Span bound (fun t=>f t ^^ g t)

theorem Span.change {f g : Nat→Bool} {D : Nat} (hf : Span D f)
    (h : ∀t, f t=g t) : Span D g := (funext h) ▸ hf

theorem constant (D : Nat) (b : Bool) : Span D (fun _=>b) := by
  cases b with
  | false => exact Span.zero
  | true =>
    apply (Span.bit (bound:=D) 0 (Nat.zero_le _)).change
    intro t
    simp [basis]

theorem widen {f : Nat→Bool} {a b : Nat} (h : a≤b) (hf : Span a f) : Span b f := by
  induction hf with
  | zero => exact Span.zero
  | bit i hi => exact Span.bit _ (Nat.le_trans hi h)
  | add _ _ u v => exact Span.add u v

private theorem and_xor (a b c : Bool) :
    ((a && b) ^^ (a && c))=(a && (b ^^ c)) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem mul_bit {g : Nat→Bool} {A B i : Nat} (hi : i≤A) (hg : Span B g) :
    Span (maxOr A B) (fun t=>basis i t && g t) := by
  induction hg with
  | zero =>
    apply (Span.zero (bound:=maxOr A B)).change
    intro t
    cases basis i t <;> rfl
  | bit j hj =>
    apply (Span.bit _ (Rule30NewtonEnvelope.point_le hi hj)).change
    intro t
    exact (Rule30NewtonMasks.product i j t).symm
  | @add f g _ _ ih₁ ih₂ =>
    apply (Span.add ih₁ ih₂).change
    intro t
    exact and_xor _ _ _

theorem multiply {f g : Nat→Bool} {A B : Nat} (hf : Span A f) (hg : Span B g) :
    Span (maxOr A B) (fun t=>f t && g t) := by
  induction hf with
  | zero => exact Span.zero
  | bit i hi => exact mul_bit hi hg
  | @add f h _ _ ih₁ ih₂ =>
    apply (Span.add ih₁ ih₂).change
    intro t
    change ((f t && g t) ^^ (h t && g t)) = ((f t ^^ h t) && g t)
    cases f t <;> cases h t <;> cases g t <;> rfl

theorem disjoin {f g : Nat→Bool} {A B : Nat} (hf : Span A f) (hg : Span B g) :
    Span (maxOr A B) (fun t=>f t || g t) := by
  have ha : A≤maxOr A B := by
    simpa using Rule30NewtonEnvelope.point_le (Nat.le_refl A) (Nat.zero_le B)
  have hb : B≤maxOr A B := by
    simpa using Rule30NewtonEnvelope.point_le (Nat.zero_le A) (Nat.le_refl B)
  apply (Span.add (Span.add (widen ha hf) (widen hb hg)) (multiply hf hg)).change
  intro t
  cases f t <;> cases g t <;> rfl

private theorem xor_shuffle (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d))=((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem primitive {f : Nat→Bool} {D : Nat} (hf : Span D f) :
    ∃g : Nat→Bool, Span (D+1) g ∧ g 0=false ∧ ∀t, g (t+1)=(g t ^^ f t) := by
  induction hf with
  | zero => exact ⟨fun _=>false,Span.zero,rfl,fun _=>rfl⟩
  | bit i hi =>
    exact ⟨basis (i+1),Span.bit _ (by omega),by simp [basis],Rule30NewtonMasks.pascal i⟩
  | @add f g _ _ ih₁ ih₂ =>
    obtain ⟨a,sa,za,ea⟩:=ih₁
    obtain ⟨b,sb,zb,eb⟩:=ih₂
    refine ⟨fun t=>a t ^^ b t,Span.add sa sb,by simp [za,zb],?_⟩
    intro t
    change (a (t+1) ^^ b (t+1))=_
    rw [ea,eb]
    exact xor_shuffle _ _ _ _

theorem integrate {f g : Nat→Bool} {D : Nat} (h : Span D f)
    (step : ∀t, g (t+1)=(g t ^^ f t)) : Span (D+1) g := by
  obtain ⟨a,sa,za,ea⟩:=primitive h
  apply (Span.add (constant _ (g 0)) sa).change
  intro t
  induction t with
  | zero => simp [za]
  | succ t ih =>
    change (g 0 ^^ a (t+1))=g (t+1)
    rw [ea,step,←Bool.xor_assoc,ih]

/-- Right-moving Rule 30 diagonal recursion, allowing all inner initial bits. -/
theorem supported (R : Nat→Nat→Bool)
    (edge : ∀t, R 0 t=true) (first : ∀t, R 1 (t+1)=(R 1 t ^^ true))
    (rule : ∀j t, R (j+2) (t+1)=(R (j+2) t ^^ (R (j+1) t || R j t))) :
    ∀j, Span (envelope j) (R j) := by
  have base : Span 0 (R 0) := (constant 0 true).change (fun t=>(edge t).symm)
  have next : Span 1 (R 1) := integrate (constant 0 true) first
  have pair : ∀j, Span (envelope j) (R j) ∧ Span (envelope (j+1)) (R (j+1)) := by
    intro j
    induction j with
    | zero => exact ⟨base,next⟩
    | succ j ih =>
      exact ⟨ih.2,integrate (disjoin ih.2 ih.1) (rule j)⟩
  exact fun j=>(pair j).1

theorem periodic_of_span {f : Nat→Bool} {D r : Nat} (hf : Span D f)
    (h : D<2^r) (t : Nat) : f (t+2^r)=f t := by
  induction hf with
  | zero => rfl
  | bit i hi => exact Rule30NewtonMasks.periodic i t r (by omega)
  | add _ _ ih₁ ih₂ => simp only [ih₁,ih₂]

/-- All moving columns obey the period cutoff obtained from the exact OR envelope. -/
theorem edge_period (R : Nat→Nat→Bool)
    (edge : ∀t, R 0 t=true) (first : ∀t, R 1 (t+1)=(R 1 t ^^ true))
    (rule : ∀j t, R (j+2) (t+1)=(R (j+2) t ^^ (R (j+1) t || R j t)))
    (j r : Nat) (bound : envelope j<2^r) (t : Nat) : R j (t+2^r)=R j t :=
  periodic_of_span (supported R edge first rule j) bound t

end Rule30NewtonOrbit
#print axioms Rule30NewtonOrbit.multiply
#print axioms Rule30NewtonOrbit.primitive
#print axioms Rule30NewtonOrbit.supported
#print axioms Rule30NewtonOrbit.periodic_of_span
#print axioms Rule30NewtonOrbit.edge_period
