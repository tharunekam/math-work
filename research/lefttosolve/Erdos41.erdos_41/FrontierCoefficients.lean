module
prelude
public import FrontierBitset

@[expose] public section
namespace Erdos41.FrontierCoefficients

/-- Adjoin an item of weight w, allowing repetitions, to a sequence of bitsets
indexed by cardinality. -/
def insert (old : Nat → Nat) (w : Nat) : Nat → Nat
  | 0 => old 0
  | n+1 => old (n+1) ||| (insert old w n <<< w)

theorem insert_iff (old : Nat → Nat) (w n t : Nat) :
    (insert old w n).testBit t=true ↔
    ∃ k, k≤n ∧ ∃ s, (old (n-k)).testBit s=true ∧ t=s+k*w := by
  induction n generalizing t with
  | zero =>
    constructor
    · intro h
      exact ⟨0,Nat.le_refl _,t,h,by simp⟩
    · rintro ⟨k,hk,s,hs,he⟩
      have hz : k=0 := by omega
      simpa [insert,hz,he] using hs
  | succ n ih =>
    rw [insert,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true_iff]
    constructor
    · rintro (h|⟨hle,h⟩)
      · exact ⟨0,Nat.zero_le _,t,by simpa using h,by simp⟩
      · have wle : w≤t := of_decide_eq_true hle
        obtain ⟨k,hk,s,hs,he⟩ := (ih _).mp h
        exact ⟨k+1,by omega,s,by simpa using hs,by rw [Nat.succ_mul]; omega⟩
    · rintro ⟨k,hk,s,hs,he⟩
      cases k with
      | zero => exact Or.inl (by simpa [he] using hs)
      | succ k =>
        have h : t=s+k*w+w := by simpa only [Nat.succ_mul,Nat.add_assoc] using he
        refine Or.inr ⟨decide_eq_true (by omega), (ih _).mpr ⟨k,by omega,s,by simpa using hs,?_⟩⟩
        omega

/-- An insertion contributes independent positive and reflected negative
weights p and q to a bivariate table of support bits. -/
def insertPair (old : Nat → Nat → Nat) (p q i j : Nat) : Nat :=
  insert (fun k => insert (old k) q j) p i

theorem insertPair_iff (old : Nat → Nat → Nat) (p q i j t : Nat) :
    (insertPair old p q i j).testBit t=true ↔
      ∃ a, a≤i ∧ ∃ b, b≤j ∧ ∃ s,
        (old (i-a) (j-b)).testBit s=true ∧ t=s+a*p+b*q := by
  rw [insertPair,insert_iff]
  constructor
  · rintro ⟨a,ha,v,hv,he⟩
    obtain ⟨b,hb,s,hs,hv'⟩ := (insert_iff _ q j v).mp hv
    exact ⟨a,ha,b,hb,s,hs,by omega⟩
  · rintro ⟨a,ha,b,hb,s,hs,he⟩
    refine ⟨a,ha,s+b*q,(insert_iff _ q j _).mpr ⟨b,hb,s,hs,rfl⟩,?_⟩
    omega

end Erdos41.FrontierCoefficients
#print axioms Erdos41.FrontierCoefficients.insertPair_iff
