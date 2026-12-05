import OMAStatements.S_mo_314229

namespace OblongPacking

open OMA.S_mo_314229

/-- Stretch a coordinate line and choose its binary displacement. -/
def stretchLine (t : ℕ) (offset : ℕ → ℕ) (v : ℕ) : ℕ := t*v + offset v

theorem stretchLine_strict (t : ℕ) (h : 2 ≤ t) (offset : ℕ → ℕ)
    (bit : ∀ n, offset n ≤ 1) : StrictMono (stretchLine t offset) := by
  intro a b hab
  have step := Nat.mul_le_mul_left t (show a+1 ≤ b by omega)
  rw [Nat.mul_add, Nat.mul_one] at step
  have ha := bit a
  unfold stretchLine
  omega

/-- Every refined grid cell belongs to a unique interval of original grid
lines. Only existence is needed to pull back a covering. -/
theorem stretchLine_cell (f : ℕ → ℕ) (zero : f 0 = 0) (side z : ℕ) (hz : z < f side) :
    ∃ c < side, f c ≤ z ∧ z < f (c+1) := by
  induction side with
  | zero => omega
  | succ side ih =>
    by_cases h : z < f side
    · obtain ⟨c,hc,lo,hi⟩ := ih h
      exact ⟨c,by omega,lo,hi⟩
    · exact ⟨side,Nat.lt_succ_self _,by omega,hz⟩

theorem stretchLine_in_interval (f : ℕ → ℕ) (mono : StrictMono f) (z c a b : ℕ)
    (lo : f c ≤ z) (hi : z < f (c+1)) :
    (f a ≤ z ∧ z < f b) ↔ (a ≤ c ∧ c < b) := by
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor
    · by_contra hn
      have h := mono.monotone (show c+1 ≤ a by omega)
      omega
    · by_contra hn
      have h := mono.monotone (show b ≤ c by omega)
      omega
  · rintro ⟨h₁,h₂⟩
    exact ⟨(mono.monotone h₁).trans lo,hi.trans_le (mono.monotone (show c+1 ≤ b by omega))⟩

/-- Apply independent increasing changes of horizontal and vertical grid
lines to an arbitrary exact square dissection. Half-open membership makes
every refined cell belong to exactly its original square's owner. -/
theorem cover_stretched_squares (K : Finset ℕ) (S : ℕ) (x y X Y : ℕ → ℕ)
    (mx : StrictMono X) (my : StrictMono Y) (x0 : X 0 = 0) (y0 : Y 0 = 0)
    (cover : ∀ i < S, ∀ j < S, ∃! k, k ∈ K ∧ x k ≤ i ∧ i < x k+k ∧
      y k ≤ j ∧ j < y k+k) :
    ∀ i < X S, ∀ j < Y S, ∃! k, k ∈ K ∧ X (x k) ≤ i ∧ i < X (x k+k) ∧
      Y (y k) ≤ j ∧ j < Y (y k+k) := by
  intro i hi j hj
  obtain ⟨c,hc,lx,ux⟩ := stretchLine_cell X x0 S i hi
  obtain ⟨d,hd,ly,uy⟩ := stretchLine_cell Y y0 S j hj
  have member (k : ℕ) :
      (k ∈ K ∧ X (x k) ≤ i ∧ i < X (x k+k) ∧ Y (y k) ≤ j ∧ j < Y (y k+k)) ↔
      (k ∈ K ∧ x k ≤ c ∧ c < x k+k ∧ y k ≤ d ∧ d < y k+k) := by
    have a := stretchLine_in_interval X mx i c (x k) (x k+k) lx ux
    have b := stretchLine_in_interval Y my j d (y k) (y k+k) ly uy
    constructor
    · rintro ⟨hk,h₁,h₂,h₃,h₄⟩
      exact ⟨hk,(a.mp ⟨h₁,h₂⟩).1,(a.mp ⟨h₁,h₂⟩).2,b.mp ⟨h₃,h₄⟩⟩
    · rintro ⟨hk,h₁,h₂,h₃,h₄⟩
      exact ⟨hk,(a.mpr ⟨h₁,h₂⟩).1,(a.mpr ⟨h₁,h₂⟩).2,b.mpr ⟨h₃,h₄⟩⟩
  obtain ⟨k,hk,uniq⟩ := cover c hc d hd
  exact ⟨k,(member k).mpr hk,fun a ha => uniq a ((member a).mp ha)⟩

end OblongPacking
