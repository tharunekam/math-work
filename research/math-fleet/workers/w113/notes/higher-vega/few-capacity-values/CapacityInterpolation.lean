import CapacityQuadratics

open Std Lean.Grind
namespace W113.CapacityInterpolation

variable {R : Type u} {ι : Type v} {κ : Type w}
variable [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def total (s : List ι) (v : ι → R) : R :=
  match s with
  | [] => 0
  | i :: t => v i + total t v

def blend (a b c : R) (u v w : ι → R) (i : ι) : R :=
  a * u i + b * v i + c * w i

def polar (edges : List (ι × ι)) (u v : ι → R) : R :=
  match edges with
  | [] => 0
  | (i,j) :: t => (u i * v j + u j * v i) + polar t u v

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_blend (s : List ι) (a b c : R) (u v w : ι → R) :
    total s (blend a b c u v w) = a * total s u + b * total s v + c * total s w := by
  induction s with
  | nil => simp [total]; grind
  | cons i t ih => simp only [total, ih, blend]; grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem polar_swap (e : List (ι × ι)) (u v : ι → R) : polar e u v = polar e v u := by
  induction e with
  | nil => rfl
  | cons ij t ih => rcases ij with ⟨i,j⟩; simp only [polar,ih]; grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem polar_blend (e : List (ι × ι)) (a b c : R) (u v w h : ι → R) :
    polar e (blend a b c u v w) h = a * polar e u h + b * polar e v h + c * polar e w h := by
  induction e with
  | nil => simp [polar]; grind
  | cons ij t ih => rcases ij with ⟨i,j⟩; simp only [polar,ih,blend]; grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem polar_blend_right (e : List (ι × ι)) (a b c : R) (u v w h : ι → R) :
    polar e h (blend a b c u v w) = a * polar e h u + b * polar e h v + c * polar e h w := by
  rw [polar_swap e h, polar_blend, polar_swap e u h, polar_swap e v h, polar_swap e w h]

def ValidHalf (s : List ι) (v y : ι → R) : Prop :=
  (∀ i, 0 ≤ y i ∧ y i ≤ 2*v i) ∧ total s y = total s v

theorem blend_valid (s : List ι) {a b c : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {u v w x y z : ι → R} (hx : ValidHalf s u x) (hy : ValidHalf s v y) (hz : ValidHalf s w z) :
    ValidHalf s (blend a b c u v w) (blend a b c x y z) := by
  obtain ⟨hx,tx⟩ := hx
  obtain ⟨hy,ty⟩ := hy
  obtain ⟨hz,tz⟩ := hz
  constructor
  · intro i
    obtain ⟨x0,xu⟩ := hx i
    obtain ⟨y0,yv⟩ := hy i
    obtain ⟨z0,zw⟩ := hz i
    have h₁ := OrderedRing.mul_nonneg ha x0
    have h₂ := OrderedRing.mul_nonneg hb y0
    have h₃ := OrderedRing.mul_nonneg hc z0
    have h₄ := OrderedRing.mul_nonneg ha (show 0 ≤ 2*u i-x i by grind)
    have h₅ := OrderedRing.mul_nonneg hb (show 0 ≤ 2*v i-y i by grind)
    have h₆ := OrderedRing.mul_nonneg hc (show 0 ≤ 2*w i-z i by grind)
    unfold blend
    grind
  · rw [total_blend,total_blend,tx,ty,tz]


open W113.CapacityQuadratics

def gap (s : List ι) (e : List (ι × ι)) (u v x y : ι → R) : R :=
  4 * total s u * total s v - 25 * polar e x y

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem gap_blend (s : List ι) (e : List (ι × ι)) (a b c : R) (u v w x y z : ι → R) :
    gap s e (blend a b c u v w) (blend a b c u v w) (blend a b c x y z) (blend a b c x y z) =
    q3 (gap s e u u x x) (gap s e u v x y) (gap s e u w x z)
       (gap s e v v y y) (gap s e v w y z) (gap s e w w z z) a b c := by
  unfold gap q3
  rw [total_blend, polar_blend, polar_blend_right, polar_blend_right, polar_blend_right,
      polar_swap e y x, polar_swap e z x, polar_swap e z y]
  grind

def portfolio (s : List ι) (e : List (ι × ι)) (rules : List κ) (weight : κ → R)
    (u v : ι → R) (x y : κ → ι → R) : R :=
  total rules fun t => weight t * gap s e u v (x t) (y t)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem portfolio_blend (s : List ι) (e : List (ι × ι)) (rules : List κ) (weight : κ → R)
    (a b c : R) (u v w : ι → R) (x y z : κ → ι → R) :
    portfolio s e rules weight (blend a b c u v w) (blend a b c u v w)
      (fun t => blend a b c (x t) (y t) (z t)) (fun t => blend a b c (x t) (y t) (z t)) =
    q3 (portfolio s e rules weight u u x x) (portfolio s e rules weight u v x y)
       (portfolio s e rules weight u w x z) (portfolio s e rules weight v v y y)
       (portfolio s e rules weight v w y z) (portfolio s e rules weight w w z z) a b c := by
  induction rules with
  | nil => simp [portfolio,total,q3]; grind
  | cons t ts ih =>
    unfold portfolio at ih ⊢
    simp only [total]
    rw [gap_blend, ih]
    unfold q3
    grind

theorem total_nonpos (s : List κ) {f : κ → R} (h : ∀ t, t ∈ s → f t ≤ 0) :
    total s f ≤ 0 := by
  induction s with
  | nil => simp [total]
  | cons t ts ih =>
    have th := h t (by simp)
    have tail := ih (fun k hk => h k (by simp [hk]))
    simp only [total]
    grind

theorem positive_weight_witness (rules : List κ) (weight f : κ → R) (hne : rules ≠ [])
    (hw : ∀ t, t ∈ rules → 0 < weight t)
    (h : 0 ≤ total rules (fun t => weight t * f t)) :
    ∃ t, t ∈ rules ∧ 0 ≤ f t := by
  cases rules with
  | nil => contradiction
  | cons t ts =>
    by_cases ex : ∃ k, k ∈ t :: ts ∧ 0 ≤ f k
    · exact ex
    · have neg : ∀ k, k ∈ t :: ts → weight k * f k < 0 := by
        intro k hk
        by_cases h0 : 0 ≤ f k
        · exact False.elim (ex ⟨k,hk,h0⟩)
        · exact OrderedRing.mul_neg_of_pos_of_neg (hw k hk) (by grind)
      have head := neg t (by simp)
      have tail := total_nonpos ts (f:=fun k => weight k*f k) (by
        intro k hk
        have := neg k (by simp [hk])
        grind)
      simp only [total] at h
      grind


/-- One of the interpolated physical rules realizes the bound certified by the three-ray gap. -/
theorem three_ray_sparse_half (s : List ι) (e : List (ι × ι)) (rules : List κ) (wt : κ → R)
    (u v w : ι → R) (x y z : κ → ι → R) (a b c : R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hn : rules ≠ [])
    (hw : ∀ t, t ∈ rules → 0 < wt t)
    (hx : ∀ t, t ∈ rules → ValidHalf s u (x t))
    (hy : ∀ t, t ∈ rules → ValidHalf s v (y t))
    (hz : ∀ t, t ∈ rules → ValidHalf s w (z t))
    (certificate : Test3 (portfolio s e rules wt u u x x) (portfolio s e rules wt u v x y)
        (portfolio s e rules wt u w x z) (portfolio s e rules wt v v y y)
        (portfolio s e rules wt v w y z) (portfolio s e rules wt w w z z)) :
    ∃ t, t ∈ rules ∧ ValidHalf s (blend a b c u v w) (blend a b c (x t) (y t) (z t)) ∧
      25 * polar e (blend a b c (x t) (y t) (z t)) (blend a b c (x t) (y t) (z t)) ≤
      4 * total s (blend a b c u v w) * total s (blend a b c u v w) := by
  have hq := (test3_iff _ _ _ _ _ _).mp certificate a b c ha hb hc
  rw [← portfolio_blend s e rules wt a b c u v w x y z] at hq
  unfold portfolio at hq
  obtain ⟨t, ht, hgap⟩ := positive_weight_witness rules wt _ hn hw hq
  refine ⟨t, ht, blend_valid s ha hb hc (hx t ht) (hy t ht) (hz t ht), ?_⟩
  unfold gap at hgap
  grind

#print axioms three_ray_sparse_half

end W113.CapacityInterpolation
