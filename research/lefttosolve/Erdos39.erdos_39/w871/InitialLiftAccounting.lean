prelude
import LiftedInventory
import Arc123Arithmetic
import Init.Data.List.Range
import Init.Data.List.Pairwise

namespace Erdos39.InitialLiftAccounting
open Arc123Arithmetic
open TwoLiftGap

/-- Scales 72 through 98 spend the same class budget, independently of which
admissible origin wins the cyclic averaging at a short window. -/
def spent : Nat → Nat
  | 0 => 0
  | n+1 => spent n+quota (72+n)

def remaining (ranks : Nat → List Nat) : Nat → List Nat
  | 0 => List.range' 0 p
  | n+1 => LiftedInventory.dropClasses (remaining ranks n) ((ranks n).map (· % p))

private theorem nd_range (s n : Nat) : (List.range' s n).Nodup := by
  induction n generalizing s with
  | zero => simp [List.range']
  | succ n ih =>
    rw [List.range'_succ,List.nodup_cons]
    refine ⟨fun h => ?_,ih _⟩
    obtain ⟨t,_,ht⟩ := List.mem_range'.mp h
    omega

theorem budget (ranks : Nat → List Nat) (origin : Nat → Nat)
    (size : ∀ k, k<27 → (ranks k).Nodup ∧ (ranks k).length=quota (72+k))
    (member : ∀ k, k<27 → ∀ r∈ranks k, r<2*p ∧ low p (origin k) r < (c:Int))
    (exclusive : ∀ k l, k<l → l<27 → ∀ r∈ranks k, ∀ s∈ranks l, r%p≠s%p)
    (n : Nat) (hn : n≤27) :
    (remaining ranks n).Nodup ∧ (remaining ranks n).length+spent n=p ∧
      ∀ x, x∈remaining ranks n ↔ x<p ∧ ∀ k, k<n → ∀ r∈ranks k, r%p≠x := by
  induction n with
  | zero =>
    refine ⟨nd_range _ _,by rw [remaining,List.length_range',spent,Nat.add_zero],?_⟩
    intro x
    constructor
    · intro h
      obtain ⟨t,ht,he⟩ := List.mem_range'.mp h
      exact ⟨by omega,by omega⟩
    · intro h
      exact List.mem_range'.mpr ⟨x,h.1,by simp⟩
  | succ n ih =>
    obtain ⟨nd,len,mem⟩ := ih (by omega)
    obtain ⟨rd,rl⟩ := size n (by omega)
    have mb := member n (by omega)
    have avail (r : Nat) (hr : r∈ranks n) : r%p∈remaining ranks n := by
      apply (mem _).mpr
      refine ⟨Nat.mod_lt _ (by decide),?_⟩
      intro k hk s hs
      exact exclusive k n hk (by omega) s hs r hr
    obtain ⟨nd',size',mem'⟩ := LiftedInventory.allocate (p:=p) (u:=(origin n:Int))
      (by decide) (by decide) nd rd (fun r hr => (mb r hr).1)
      (fun r hr => Int.lt_trans (mb r hr).2 (by decide : (c:Int)<p)) avail
    refine ⟨nd',?_,?_⟩
    · rw [remaining,spent]
      omega
    · intro x
      rw [remaining,mem',mem]
      constructor
      · rintro ⟨⟨hx,hbefore⟩,hnone⟩
        refine ⟨hx,?_⟩
        intro k hk r hr
        by_cases he : k=n
        · subst k
          exact hnone r hr
        · exact hbefore k (by omega) r hr
      · rintro ⟨hx,hprev⟩
        exact ⟨⟨hx,fun k hk => hprev k (by omega)⟩, hprev n (by omega)⟩

theorem total : spent 27=202371510307 ∧ free 0=774797628489712 ∧
    202371510307+774797628489712=p := by decide

end Erdos39.InitialLiftAccounting
