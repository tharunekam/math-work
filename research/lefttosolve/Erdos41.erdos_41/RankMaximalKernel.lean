module
prelude
public import Init.Data.Nat.Basic
public import Init.WF
public import Init.Omega
public import Init.RCases

@[expose] public section
namespace Erdos41.RankMaximalKernel

/-- Count the marked ranks in a finite half-open interval. -/
def marked (p : Nat → Bool) : Nat → Nat → Nat
  | _, 0 => 0
  | i, n+1 => (if p i then 1 else 0) + marked p (i+1) n

theorem marked_le (p : Nat → Bool) (i n : Nat) : marked p i n ≤ n := by
  induction n generalizing i with
  | zero => simp [marked]
  | succ n ih =>
    have tail := ih (i+1)
    cases hp : p i <;> simp [marked,hp] <;> omega

theorem marked_split (p : Nat → Bool) (i m n : Nat) :
    marked p i (m+n) = marked p i m + marked p (i+m) n := by
  induction m generalizing i with
  | zero => simp [marked]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [marked]
    rw [ih (i+1)]
    have hs : i+1+m=i+(m+1) := by omega
    rw [hs]
    omega

/-- A finite one-sided weak maximal inequality. Every marked rank selects its
own forward interval. The whole set of starting points costs at most the
available increase divided by the common price per rank. -/
theorem maximal_count (g : Nat → Nat) (p : Nat → Bool)
    (mono : ∀ u v, u ≤ v → g u ≤ g v) (start width price : Nat)
    (witness : ∀ i, start ≤ i → i < start+width → p i = true →
      ∃ d, 0 < d ∧ i+d ≤ start+width ∧ g i + price*d ≤ g (i+d)) :
    g start + price*marked p start width ≤ g (start+width) := by
  induction width using Nat.strongRecOn generalizing start with
  | ind width smaller =>
    cases width with
    | zero => simp [marked]
    | succ n =>
      cases hp : p start with
      | false =>
        have tail := smaller n (by omega) (start+1) (by
          intro i hi hlast hm
          obtain ⟨v,hv,hr,hg⟩ := witness i (by omega) (by omega) hm
          exact ⟨v,hv,by omega,hg⟩)
        have before := mono start (start+1) (by omega)
        have endEq : start+1+n=start+(n+1) := by omega
        rw [endEq] at tail
        simp [marked,hp]
        omega
      | true =>
        obtain ⟨d,hd,room,hg⟩ := witness start (by omega) (by omega) hp
        let rest := n+1-d
        have decomp : n+1=d+rest := by dsimp [rest]; omega
        have endEq : start+d+rest=start+(n+1) := by omega
        have tail := smaller rest (by dsimp [rest]; omega) (start+d) (by
          intro i hi hlast hm
          obtain ⟨v,hv,hr,hg⟩ := witness i (by omega) (by omega) hm
          exact ⟨v,hv,by omega,hg⟩)
        rw [endEq] at tail
        have first := Nat.mul_le_mul_left price (marked_le p start d)
        rw [decomp, marked_split, Nat.mul_add]
        rw [← decomp]
        omega

end Erdos41.RankMaximalKernel
#print axioms Erdos41.RankMaximalKernel.maximal_count
