import SeamDivisors
import Mathlib.NumberTheory.Divisors
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
namespace JSP550CertifiedOverlap
open Finset JSP550Seams
/-- Completeness over arbitrary natural starts, using exact endpoint divisors. -/
private theorem transfer (k A B : ℕ) (hk : 0 < k) (ha : lcmInterval 0 k = A) (hb : lcmInterval 0 (k+2) = B)
    (hA : A ≠ 0) (hB : B ≠ 0) (known : Finset (ℕ × ℕ))
    (left : ∀ t ∈ A.divisors, ∀ d ∈ Finset.Icc 1 (k-1),
      d ≤ t → lcmInterval (t-d) k = lcmInterval t k → (t-d+1,t+1) ∈ known)
    (right : ∀ t ∈ B.divisors, ∀ d ∈ Finset.Icc k (k+2),
      d+1 ≤ t → lcmInterval (t-1-d) k ≠ lcmInterval (t-1) k)
    (n m : ℕ) (hn : n < m) (hm : m ≤ n+k+2)
    (h : lcmInterval n k = lcmInterval m k) : (n+1,m+1) ∈ known := by
  by_cases hov : m < n+k
  · have hs := (overlap_seams hn hov h).1
    rw [ha] at hs
    have hl := left m (Nat.mem_divisors.mpr ⟨hs,hA⟩) (m-n) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) (by omega)
    simpa only [show m-(m-n)=n by omega] using (hl (by simpa only [show m-(m-n)=n by omega] using h))
  · have hs := (disjoint_seams (H:=k+2) hk (by omega) (by omega) h).2
    rw [hb] at hs
    have hr := right (m+1) (Nat.mem_divisors.mpr ⟨hs,hB⟩) (m-n) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) (by omega)
    exact False.elim (hr (by simpa only [show m+1-1=m by omega, show m-(m-n)=n by omega] using h))

def pairs5 : Finset (ℕ × ℕ) := {(1, 2), (5, 6), (10, 11), (15, 16)}

theorem classify5 (n m : ℕ) (hn : n < m) (hm : m ≤ n+5+2) :
    lcmInterval n 5 = lcmInterval m 5 ↔ (n+1,m+1) ∈ pairs5 := by
  constructor
  · exact transfer 5 60 420 (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) pairs5 (by decide +kernel) (by decide +kernel) n m hn hm
  · intro hp
    have valid : ∀ t ∈ pairs5, lcmInterval (t.1-1) 5 = lcmInterval (t.2-1) 5 := by decide +kernel
    exact (by simpa using valid (n+1,m+1) hp)
#print axioms classify5

def pairs6 : Finset (ℕ × ℕ) := {(4, 5), (6, 7), (14, 16)}

theorem classify6 (n m : ℕ) (hn : n < m) (hm : m ≤ n+6+2) :
    lcmInterval n 6 = lcmInterval m 6 ↔ (n+1,m+1) ∈ pairs6 := by
  constructor
  · exact transfer 6 60 840 (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) pairs6 (by decide +kernel) (by decide +kernel) n m hn hm
  · intro hp
    have valid : ∀ t ∈ pairs6, lcmInterval (t.1-1) 6 = lcmInterval (t.2-1) 6 := by decide +kernel
    exact (by simpa using valid (n+1,m+1) hp)
#print axioms classify6

def pairs7 : Finset (ℕ × ℕ) := {(3, 4), (5, 6), (7, 8), (14, 15), (21, 22), (28, 29), (35, 36)}

theorem classify7 (n m : ℕ) (hn : n < m) (hm : m ≤ n+7+2) :
    lcmInterval n 7 = lcmInterval m 7 ↔ (n+1,m+1) ∈ pairs7 := by
  constructor
  · exact transfer 7 420 2520 (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) pairs7 (by decide +kernel) (by decide +kernel) n m hn hm
  · intro hp
    have valid : ∀ t ∈ pairs7, lcmInterval (t.1-1) 7 = lcmInterval (t.2-1) 7 := by decide +kernel
    exact (by simpa using valid (n+1,m+1) hp)
#print axioms classify7

end JSP550CertifiedOverlap
