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


/-- The four offset bits have odd sum precisely when one pair of opposite
edges changes. This is the linear equation over the two-element field
used in a coordinate-line search. -/
theorem oneWarpChange_iff_odd (bx byOffset : ℕ → ℕ) (x y k : ℕ)
    (xb : ∀ a, bx a ≤ 1) (yb : ∀ a, byOffset a ≤ 1) :
    OneWarpChange bx byOffset x y k ↔
      (bx x + bx (x+k) + byOffset y + byOffset (y+k)) % 2 = 1 := by
  have x₀ := xb x
  have x₁ := xb (x+k)
  have y₀ := yb y
  have y₁ := yb (y+k)
  unfold OneWarpChange
  omega

/-- Every integer displacement making the two spans consecutive satisfies
the same odd four-endpoint condition, even when the offsets are unbounded. -/
theorem odd_endpoints_of_consecutive (side left right bottom top : ℤ)
    (consecutive : (side+right-left)+1 = side+top-bottom ∨
      (side+top-bottom)+1 = side+right-left) :
    (left+right+bottom+top) % 2 = 1 := by omega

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

/-- Transport an exact half-open cell covering to its distinct oblong labels.
The coordinates supplied to the registered predicate are obtained by taking
the unique original square for each label. -/
theorem registered_tiles_of_relabel (K : Finset ℕ) (S : ℕ) (hS : 0 < S)
    (label left bottom right top : ℕ → ℕ) (rotation : ℕ → Bool)
    (distinct : Set.InjOn label (↑K : Set ℕ))
    (endpoints : ∀ k ∈ K,
      left k + wd (label k) (rotation k) = right k ∧
      bottom k + ht (label k) (rotation k) = top k)
    (bound : ∀ k ∈ K, right k ≤ S ∧ top k ≤ S)
    (cover : ∀ i < S, ∀ j < S, ∃! k, k ∈ K ∧ left k ≤ i ∧ i < right k ∧
      bottom k ≤ j ∧ j < top k) : Tiles (K.image label) := by
  classical
  let src := fun l => if hl : ∃ k ∈ K, label k = l then Classical.choose hl else 0
  have known (k : ℕ) (hk : k ∈ K) : src (label k) = k := by
    have h : ∃ a ∈ K, label a = label k := ⟨k,hk,rfl⟩
    simp only [src,dif_pos h]
    exact distinct (Classical.choose_spec h).1 hk (Classical.choose_spec h).2
  refine ⟨S,hS,fun l => left (src l),fun l => bottom (src l),fun l => rotation (src l),?_,?_⟩
  · intro l hl
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hl
    simpa only [known k hk,(endpoints k hk).1,(endpoints k hk).2] using bound k hk
  · intro i hi j hj
    obtain ⟨k,hk,uniq⟩ := cover i hi j hj
    refine ⟨label k,?_,?_⟩
    · exact ⟨Finset.mem_image.mpr ⟨k,hk.1,rfl⟩,by simpa only [known k hk.1,
        (endpoints k hk.1).1,(endpoints k hk.1).2] using hk.2⟩
    · intro l hl
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl.1
      have raw : left a ≤ i ∧ i < right a ∧ bottom a ≤ j ∧ j < top a := by
        simpa only [known a ha,(endpoints a ha).1,(endpoints a ha).2] using hl.2
      exact congrArg label (uniq a ⟨ha,raw⟩)

/-- Uniform expansion followed by binary offsets on the lattice lines of
a perfect squared square. If exactly one opposite-edge pair changes on
each tile, the image of its distinct positive labels tiles a square in the
exact sense of the registered MathOverflow problem. -/
theorem binary_perturbation_tiles (K : Finset ℕ) (S t : ℕ) (side : 0 < S) (scale : 2 ≤ t)
    (x y bx byOffset : ℕ → ℕ) (xb : ∀ a, bx a ≤ 1) (yb : ∀ a, byOffset a ≤ 1)
    (x0 : bx 0 = 0) (y0 : byOffset 0 = 0) (outer : bx S = byOffset S)
    (positive : ∀ k ∈ K, 0 < k)
    (changeSide : ∀ k ∈ K, OneWarpChange bx byOffset (x k) (y k) k)
    (bound : ∀ k ∈ K, x k+k ≤ S ∧ y k+k ≤ S)
    (cover : ∀ i < S, ∀ j < S, ∃! k, k ∈ K ∧ x k ≤ i ∧ i < x k+k ∧ y k ≤ j ∧ j < y k+k) :
    Tiles (K.image (warpLabel t bx byOffset x y)) := by
  let X := stretchLine t bx
  let Y := stretchLine t byOffset
  let label := warpLabel t bx byOffset x y
  let rotation := warpRotation t bx byOffset x y
  have mx := stretchLine_strict t scale bx xb
  have my := stretchLine_strict t scale byOffset yb
  have hx0 : X 0 = 0 := by simp [X,stretchLine,x0]
  have hy0 : Y 0 = 0 := by simp [Y,stretchLine,y0]
  have XY : Y S = X S := by simp [X,Y,stretchLine,outer]
  have hS : 0 < X S := by simpa only [hx0] using (show X 0 < X S from mx side)
  have dims (k : ℕ) (hk : k ∈ K) := warp_dimensions t scale bx byOffset x y xb yb k
    (positive k hk) (changeSide k hk)
  have inj : Set.InjOn label (↑K : Set ℕ) := disjoint_warp_labels K t scale label
    (fun k hk => (dims k hk).2.2.2)
  apply registered_tiles_of_relabel K (X S) hS label (fun k => X (x k)) (fun k => Y (y k))
    (fun k => X (x k+k)) (fun k => Y (y k+k)) rotation inj
  · intro k hk
    obtain ⟨a,b,_⟩ := dims k hk
    exact ⟨by simpa only [label,rotation,a] using warpSpan_endpoint t scale bx xb (x k) k,
      by simpa only [label,rotation,b] using warpSpan_endpoint t scale byOffset yb (y k) k⟩
  · intro k hk
    exact ⟨mx.monotone (bound k hk).1,(my.monotone (bound k hk).2).trans_eq XY⟩
  · intro i hi j hj
    exact cover_stretched_squares K S x y X Y mx my hx0 hy0 cover i hi j (by simpa only [XY] using hj)

end OblongPacking
