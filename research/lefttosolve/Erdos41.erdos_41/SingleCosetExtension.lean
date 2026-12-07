module
prelude
public import CollisionFreeInsertion

@[expose] public section
namespace Erdos41.SingleCosetExtension
open PrefixTransplant

private theorem sum_residue {P : Nat → Prop} (b : Nat)
    (oneClass : ∀ a, P a → a % 3 = b % 3) (l : List Nat) (hl : Supported P l) :
    l.sum % 3 = (l.length * b) % 3 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := oneClass a (hl a (.head _))
    have ht := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    calc
      (a + l.sum) % 3 = (a % 3 + l.sum % 3) % 3 := Nat.add_mod _ _ _
      _ = ((l.length * b) % 3 + b % 3) % 3 := by rw [ha,ht,Nat.add_comm]
      _ = (l.length * b + b) % 3 := (Nat.add_mod _ _ _).symm

/-- A site outside the old residue class modulo three is admissible exactly
when its full diagonal is absent from the old triple sums. -/
theorem insert_iff {P : Nat → Prop} {b x seed : Nat} (B : B3 P) (hs : P seed)
    (oneClass : ∀ a, P a → a % 3 = b % 3) (outside : x % 3 ≠ b % 3) :
    B3 (fun a => a = x ∨ P a) ↔
      ∀ v : List Nat, Supported P v → v.length = 3 → 3*x ≠ v.sum := by
  constructor
  · intro enlarged v hv size equal
    have diagonal : Supported (fun a => a=x ∨ P a) (List.replicate 3 x) := by
      intro a ha
      exact Or.inl (List.eq_of_mem_replicate ha)
    have old : Supported (fun a => a=x ∨ P a) v :=
      fun a ha => Or.inr (hv a ha)
    have perm := enlarged (List.replicate 3 x) v diagonal old (by simp) size
      (by simpa only [List.sum_replicate_nat] using equal)
    have mem : x ∈ v := perm.mem_iff.mp (by simp)
    exact outside (oneClass x (hv x mem))
  · intro absent
    apply CollisionFreeInsertion.b3_insert B hs
    intro k u v pos lengthU lengthV hu hv eqv
    have nu := sum_residue b oneClass u hu
    have nv := sum_residue b oneClass v hv
    rw [lengthV] at nv
    have options : k=1 ∨ k=2 ∨ k=3 := by omega
    rcases options with rfl | rfl | rfl
    · have size : u.length=2 := by omega
      rw [size] at nu
      omega
    · have size : u.length=1 := by omega
      rw [size] at nu
      omega
    · cases u with
      | nil => exact absent v hv lengthV (by simpa using eqv)
      | cons a rest => simp only [List.length_cons] at lengthU; omega

end Erdos41.SingleCosetExtension
#print axioms Erdos41.SingleCosetExtension.insert_iff
