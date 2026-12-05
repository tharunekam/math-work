module

prelude
public import FiniteFibers
public import Init.Data.List.Pairwise
import Init.ByCases
import Init.RCases

@[expose] public section
namespace A154258.Multiplicity.Core

/-- The full list of inputs below the cutoff with more than the requested degree. -/
def heavyInputs (degree : Nat → Nat) (threshold : Nat) : Nat → List Nat
  | 0 => []
  | r+1 => if threshold < degree r then r :: heavyInputs degree threshold r
    else heavyInputs degree threshold r

theorem mem_heavyInputs (degree : Nat → Nat) (threshold r n : Nat) :
    n ∈ heavyInputs degree threshold r ↔ n < r ∧ threshold < degree n := by
  induction r with
  | zero => simp [heavyInputs]
  | succ r ih =>
    by_cases h : threshold < degree r
    · simp only [heavyInputs,if_pos h,List.mem_cons,ih]
      constructor
      · intro hn
        rcases hn with hEq | ⟨hn,hval⟩
        · subst n
          exact ⟨Nat.lt_succ_self _,h⟩
        · exact ⟨by omega,hval⟩
      · intro ⟨hn,hval⟩
        by_cases hEq : n=r
        · exact Or.inl hEq
        · exact Or.inr ⟨by omega,hval⟩
    · simp only [heavyInputs,if_neg h,ih]
      constructor
      · intro ⟨hn,hval⟩
        exact ⟨by omega,hval⟩
      · intro ⟨hn,hval⟩
        have hne : n ≠ r := fun he => h (he ▸ hval)
        exact ⟨by omega,hval⟩

theorem heavyInputs_nodup (degree : Nat → Nat) (threshold r : Nat) :
    (heavyInputs degree threshold r).Nodup := by
  induction r with
  | zero => simp [heavyInputs]
  | succ r ih =>
    by_cases h : threshold < degree r
    · rw [heavyInputs,if_pos h]
      exact List.nodup_cons.mpr ⟨fun hm => Nat.lt_irrefl _ ((mem_heavyInputs ..).mp hm).1,ih⟩
    · simpa only [heavyInputs,if_neg h] using ih

theorem bounded_fiber_sum {α : Type} (f : α → Nat) (xs : List α)
    (r k cap : Nat) (hcap : ∀ n < r, (fiber f xs n).length ≤ cap) :
    accounted f xs r ≤ r*k + (heavyInputs (fun n => (fiber f xs n).length) k r).length*cap := by
  induction r with
  | zero => simp [accounted,heavyInputs]
  | succ r ih =>
    have prev := ih (fun n hn => hcap n (by omega))
    have last := hcap r (Nat.lt_succ_self r)
    by_cases h : k < (fiber f xs r).length
    · simp only [accounted,heavyInputs,if_pos h,List.length_cons,Nat.succ_mul]
      omega
    · simp only [accounted,heavyInputs,if_neg h,Nat.succ_mul]
      omega

/-- The finite witnesses yield many distinct high-degree inputs whenever their
total exceeds the number of inputs times the threshold plus the number of
exceptional inputs times the fiber cap. -/
theorem many_large_fibers {α : Type} (f : α → Nat) (xs : List α) (r k cap b : Nat)
    (maps : ∀ x ∈ xs, f x < r) (hcap : ∀ n < r, (fiber f xs n).length ≤ cap)
    (supply : r*k + b*cap < xs.length) :
    ∃ ns : List Nat, ns.Nodup ∧ b < ns.length ∧
      ∀ n ∈ ns, n < r ∧ k < (fiber f xs n).length := by
  let degree := fun n => (fiber f xs n).length
  let ns := heavyInputs degree k r
  have hm := bounded_fiber_sum f xs r k cap hcap
  rw [accounted_all f xs r maps] at hm
  refine ⟨ns,heavyInputs_nodup ..,?_,fun n hn => (mem_heavyInputs degree k r n).mp hn⟩
  by_cases done' : b < ns.length
  · exact done'
  · have hle : ns.length ≤ b := by omega
    have hmul := Nat.mul_le_mul_right cap hle
    change xs.length ≤ r*k+ns.length*cap at hm
    omega

end A154258.Multiplicity.Core

#print axioms A154258.Multiplicity.Core.bounded_fiber_sum
#print axioms A154258.Multiplicity.Core.many_large_fibers
