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

/-- Width or height of one side after its two boundary lines move. -/
def warpSpan (t : ℕ) (offset : ℕ → ℕ) (a k : ℕ) : ℕ :=
  stretchLine t offset (a+k) - stretchLine t offset a

def warpLabel (t : ℕ) (bx byOffset x y : ℕ → ℕ) (k : ℕ) : ℕ :=
  min (warpSpan t bx (x k) k) (warpSpan t byOffset (y k) k)

def warpRotation (t : ℕ) (bx byOffset x y : ℕ → ℕ) (k : ℕ) : Bool :=
  decide (warpSpan t bx (x k) k ≤ warpSpan t byOffset (y k) k)

/-- A binary offset changes on exactly one pair of opposite sides. -/
def OneWarpChange (bx byOffset : ℕ → ℕ) (x y k : ℕ) : Prop :=
  (bx (x+k) = bx x ∧ byOffset (y+k) ≠ byOffset y) ∨
  (bx (x+k) ≠ bx x ∧ byOffset (y+k) = byOffset y)

theorem warpSpan_endpoint (t : ℕ) (ht : 2 ≤ t) (offset : ℕ → ℕ) (bit : ∀ a, offset a ≤ 1)
    (a k : ℕ) : stretchLine t offset a + warpSpan t offset a k = stretchLine t offset (a+k) := by
  have h := (stretchLine_strict t ht offset bit).monotone (show a ≤ a+k by omega)
  exact (Nat.add_comm _ _).trans (Nat.sub_add_cancel h)

theorem warpSpan_balance (t : ℕ) (ht : 2 ≤ t) (offset : ℕ → ℕ) (bit : ∀ a, offset a ≤ 1)
    (a k : ℕ) : warpSpan t offset a k + offset a = t*k + offset (a+k) := by
  have h := warpSpan_endpoint t ht offset bit a k
  simp only [stretchLine,Nat.mul_add] at h
  omega

/-- Binary perturbation converts a positive k-square to an oblong. Its new
label lies in the two-element interval from t*k-1 through t*k. -/
theorem warp_dimensions (t : ℕ) (ht : 2 ≤ t) (bx byOffset x y : ℕ → ℕ)
    (xb : ∀ a, bx a ≤ 1) (yb : ∀ a, byOffset a ≤ 1) (k : ℕ) (hk : 0 < k)
    (changeSide : OneWarpChange bx byOffset (x k) (y k) k) :
    let l := warpLabel t bx byOffset x y k
    let rot := warpRotation t bx byOffset x y k
    wd l rot = warpSpan t bx (x k) k ∧ OMA.S_mo_314229.ht l rot = warpSpan t byOffset (y k) k ∧
      0 < l ∧ l ≤ t*k ∧ t*k ≤ l+1 := by
  let w := warpSpan t bx (x k) k
  let h := warpSpan t byOffset (y k) k
  have ex := warpSpan_balance t ht bx xb (x k) k
  have ey := warpSpan_balance t ht byOffset yb (y k) k
  change w + bx (x k) = t*k + bx (x k+k) at ex
  change h + byOffset (y k) = t*k + byOffset (y k+k) at ey
  have a := xb (x k)
  have b := xb (x k+k)
  have c := yb (y k)
  have d := yb (y k+k)
  have big : t ≤ t*k := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left t (show 1 ≤ k by omega)
  change wd (min w h) (decide (w ≤ h)) = w ∧ OMA.S_mo_314229.ht (min w h) (decide (w ≤ h)) = h ∧
    0 < min w h ∧ min w h ≤ t*k ∧ t*k ≤ min w h+1
  rcases changeSide with ⟨flat,flip⟩ | ⟨flip,flat⟩ <;> by_cases wh : w ≤ h
  all_goals first
    | rw [Nat.min_eq_left wh]; simp [wd,OMA.S_mo_314229.ht,wh] <;> omega
    | rw [Nat.min_eq_right (by omega : h ≤ w)]; simp [wd,OMA.S_mo_314229.ht,wh] <;> omega

/-- Consecutive square sizes never yield the same oblong label once the
scale is at least two. The statement applies to any dissection with
distinct original sizes. -/
theorem disjoint_warp_labels (K : Finset ℕ) (t : ℕ) (scale : 2 ≤ t) (label : ℕ → ℕ)
    (rangeLabel : ∀ k ∈ K, label k ≤ t*k ∧ t*k ≤ label k+1) :
    Set.InjOn label (↑K : Set ℕ) := by
  have increasing (a b : ℕ) (ha : a ∈ K) (hb : b ∈ K) (ab : a < b) : label a < label b := by
    have step := Nat.mul_le_mul_left t (show a+1 ≤ b by omega)
    rw [Nat.mul_add, Nat.mul_one] at step
    have low := (rangeLabel a ha).1
    have high := (rangeLabel b hb).2
    omega
  intro i hi j hj eq
  rcases lt_trichotomy i j with h | h | h
  · have := increasing i j hi hj h; omega
  · exact h
  · have := increasing j i hj hi h; omega

end OblongPacking
