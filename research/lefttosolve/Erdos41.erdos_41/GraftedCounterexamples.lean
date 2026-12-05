module
prelude
public import PrefixTransplant
public import Init.Omega
public import Init.RCases
@[expose] public section

namespace Erdos41.PrefixTransplant

/-- The native-list formulation of a cubic-bounded increasing B₃ sequence. -/
def Counterexample : Prop :=
  ∃ (D : Nat) (f : Nat → Nat), (∀ i j, i < j → f i < f j) ∧
    (∀ i, f i ≤ D*(i+1)^3) ∧ B3 (fun x => ∃ i, f i = x)

/-- The sequence lies in a B₃ set whose entire initial segment is prescribed. -/
def PrescribedExtension (P : Nat → Prop) (M : Nat) : Prop :=
  ∃ (B : Nat → Prop) (D : Nat) (f : Nat → Nat),
    B3 B ∧ (∀ x, (B x ∧ x ≤ M) ↔ P x) ∧ (∀ i j, i < j → f i < f j) ∧
    (∀ i, B (f i)) ∧ ∀ i, f i ≤ D*(i+1)^3

/-- A counterexample exists if and only if a counterexample exists over
any specified nonempty bounded B₃ prefix, with a possibly different cubic constant. -/
theorem counterexample_iff_prescribed (P : Nat → Prop) (M p : Nat)
    (hP : B3 P) (hp : P p) (hM : ∀ x, P x → x ≤ M) :
    Counterexample ↔ PrescribedExtension P M := by
  constructor
  · rintro ⟨D,f,hf,hc,hB⟩
    let r := M*3+1
    let L := r*3+1
    let B := Graft P (fun x => ∃ i, f i = x) r L
    have hr : M*3 < r := Nat.lt_succ_self _
    have hL : r*3 < L := Nat.lt_succ_self _
    have hm : M < r := by omega
    have hl : 0 < L := by omega
    refine ⟨B,r+L*D,fun i => r+L*f i,?_,?_,?_,?_,?_⟩
    · exact graft_B3 hP hB p (f 0) hp ⟨0,rfl⟩ hM hr hL
    · intro x
      constructor
      · rintro ⟨hx,hy⟩
        rcases hx with h | ⟨a,_,he⟩
        · exact h
        · omega
      · intro hx
        exact ⟨Or.inl hx,hM _ hx⟩
    · intro i j hij
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (hf _ _ hij) hl) r
    · intro i
      exact Or.inr ⟨f i,⟨i,rfl⟩,rfl⟩
    · intro i
      have h₁ := Nat.mul_le_mul_left L (hc i)
      have hpw : 0 < (i+1)^3 := Nat.pow_pos (Nat.succ_pos _)
      have h₂ : r ≤ r*(i+1)^3 := Nat.le_mul_of_pos_right r hpw
      rw [Nat.add_mul, Nat.mul_assoc]
      exact Nat.add_le_add h₂ h₁
  · rintro ⟨B,D,f,hB,_,hf,hin,hc⟩
    refine ⟨D,f,hf,hc,?_⟩
    intro u v hu hv lu lv he
    apply hB u v _ _ lu lv he
    · intro x hx
      obtain ⟨i,rfl⟩ := hu x hx
      exact hin i
    · intro x hx
      obtain ⟨i,rfl⟩ := hv x hx
      exact hin i

end Erdos41.PrefixTransplant
#print axioms Erdos41.PrefixTransplant.counterexample_iff_prescribed
