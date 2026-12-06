import Mathlib.RingTheory.RootsOfUnity.Complex

namespace Erdos132.RegularRimRootSets

def roots (n : ℕ) : Set ℂ := {x | x^n = 1}

def shape (n : ℕ) (center puncture : Bool) : Set ℂ :=
  (if center then {0} else ∅) ∪ (if puncture then roots n \ {1} else roots n)

theorem power_roots {n : ℕ} [NeZero n] {u : ℂ} (h : IsPrimitiveRoot u n) :
    Set.range (fun k : Fin n => u^k.val) = roots n := by
  ext x
  constructor
  · rintro ⟨k,rfl⟩
    change (u^k.val)^n = 1
    rw [←pow_mul,Nat.mul_comm,pow_mul,h.pow_eq_one,one_pow]
  · intro hx
    obtain ⟨k,lt,val⟩ := h.eq_pow_of_pow_eq_one hx
    exact ⟨⟨k,lt⟩,val⟩

/-- Rotating by the omitted direction identifies every punctured rim with
the same root set punctured at 1, independently of its primitive generator. -/
theorem punctured {n : ℕ} [NeZero n] (large : 2 ≤ n) {u : ℂ} (h : IsPrimitiveRoot u n) :
    Set.range (fun k : Fin (n-1) => u^k.val) =
      (fun x : ℂ => u^(n-1)*x) '' (roots n \ {1}) := by
  have wrap (j : ℕ) : u^(n-1)*u^(j+1)=u^j := by
    rw [←pow_add,show n-1+(j+1)=n+j by omega,pow_add,h.pow_eq_one,one_mul]
  ext x
  constructor
  · rintro ⟨k,rfl⟩
    have low : k.val+1 < n := by have := k.isLt; omega
    refine ⟨u^(k.val+1),⟨?_,?_⟩,wrap k.val⟩
    · rw [←power_roots h]
      exact ⟨⟨k.val+1,low⟩,rfl⟩
    · exact h.pow_ne_one_of_pos_of_lt (by omega) low
  · rintro ⟨z,⟨inRoots,ne⟩,rfl⟩
    obtain ⟨j,lt,value⟩ := h.eq_pow_of_pow_eq_one inRoots
    have pos : 0 < j := by
      by_contra! zero
      have jf : j=0 := by omega
      exact ne (by simpa [jf] using value.symm)
    let k : Fin (n-1) := ⟨j-1, by omega⟩
    refine ⟨k,?_⟩
    change u^(j-1) = u^(n-1)*z
    rw [←value]
    have idx : j-1+1=j := by omega
    simpa only [idx] using (wrap (j-1)).symm

end Erdos132.RegularRimRootSets
#print axioms Erdos132.RegularRimRootSets.power_roots
#print axioms Erdos132.RegularRimRootSets.punctured
