import QuartetEdges
import IsolatedPattern

namespace SunA154258.Quartet

def Box (n m : ℕ) : Prop :=
  ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ s ≤ m ∧ t ≤ m ∧
    (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t^2 = n

def ExactHeight (n m : ℕ) : Prop := Box n m ∧ ¬Box n (m-1)

theorem consecutive_heights (r B : ℕ) (hk : (r+5)%3 ≠ 0) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ Odd p ∧
      let x := Nat.fib (r+5)^2
      ExactHeight (p+x) (2*r+8) ∧ ExactHeight (p+(x+1)) (r+5) ∧
      ExactHeight (p+(x+2)) (r+5) ∧ ExactHeight (p+(x+3)) (r+5) := by
  let x := Nat.fib (r+5)^2
  let m := 2*r+8
  let D := x+3+Nat.fib m+Nat.fib m^2
  obtain ⟨p,hB,hp,hod,_,unique⟩ := A154258.Isolated.repeat_pattern D B
  refine ⟨p,hB,hp,hod,?_⟩
  have prime_box {j s t K : ℕ} (hs : 1<s) (ht : 1<t) (hsm : s≤K) (htm : t≤K)
      (par : Odd (Nat.fib s) ∨ Odd (Nat.fib t))
      (eq : Nat.fib s + Nat.fib t^2 = x+j) : Box (p+(x+j)) K :=
    ⟨p,s,t,hp,hod,hs,ht,hsm,htm,par,by omega⟩
  have excludes {j K : ℕ} (hj : j≤3) (hK : K≤m)
      (sep : ∀ s t : ℕ, 1<s → s≤K → t≤K → Nat.fib s+Nat.fib t^2 ≠ x+j) :
      ¬Box (p+(x+j)) K := by
    rintro ⟨q,s,t,hq,_,hs,_,hsK,htK,_,eq⟩
    have h₁ := Nat.fib_mono (hsK.trans hK)
    have h₂ := Nat.pow_le_pow_left (Nat.fib_mono (htK.trans hK)) 2
    have hd : x+j≤D := by dsimp [D]; omega
    have hc : Nat.fib s+Nat.fib t^2≤D := by dsimp [D]; omega
    exact sep s t hs hsK htK ((unique (x+j) _ q hd hc hq (by omega)).2)
  have odd_k : Odd (Nat.fib (r+5)) := Nat.odd_iff.mpr (by simpa [hk] using fib_parity (r+5))
  have odd_zero : Odd (Nat.fib (2*r+8)) ∨ Odd (Nat.fib (r+3)) := by
    by_cases hh : (2*r+8)%3=0
    · right
      have ha : (r+3)%3≠0 := by omega
      exact Nat.odd_iff.mpr (by simpa [ha] using fib_parity (r+3))
    · left
      exact Nat.odd_iff.mpr (by simpa [hh] using fib_parity (2*r+8))
  have first : ExactHeight (p+(x+0)) m := by
    constructor
    · exact prime_box (s := 2*r+8) (t := r+3) (by omega) (by omega) (Nat.le_refl _)
        (by dsimp [m]; omega) odd_zero (by simpa [x] using square_split r)
    · apply excludes (by omega) (by omega)
      intro s t hs hsm _
      exact square_excludes_short_linear (r := r) (s := s) (t := t)
          (by dsimp [m] at hsm; omega) hs
  have other {j s : ℕ} (hj : j≤3) (hs : 1<s) (hst : s≤r+5) (fs : Nat.fib s = j) :
      ExactHeight (p+(x+j)) (r+5) := by
    constructor
    · apply prime_box hs (by omega : 1 < r+5) hst (Nat.le_refl _) (Or.inr odd_k)
      rw [fs]
      exact Nat.add_comm _ _
    · apply excludes hj (by dsimp [m]; omega)
      intro u v _ hu hv
      have lt := below_square (r := r) (s := u) (t := v) (by omega) (by omega)
      change Nat.fib u + Nat.fib v^2 < x at lt
      omega
  exact ⟨first,other (s := 2) (by decide) (by decide) (by omega) (by decide),
    other (s := 3) (by decide) (by decide) (by omega) (by decide),
    other (s := 4) (by decide) (by decide) (by omega) (by decide)⟩

#print axioms consecutive_heights
end SunA154258.Quartet
