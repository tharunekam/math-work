import CapacityInterpolation

open Std Lean.Grind
open W113.CapacityInterpolation
namespace W113.FiniteCapacityInterpolation

variable {R : Type u} {ι : Type v} {κ : Type w} {ρ : Type x}
variable [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def addScaled (a : R) (u v : ι → R) (i : ι) : R := a * u i + v i

def combine (rays : List ρ) (a : ρ → R) (u : ρ → ι → R) : ι → R :=
  match rays with
  | [] => fun _ => 0
  | j :: tail => addScaled (a j) (u j) (combine tail a u)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_zero (s : List ι) : total s (fun _ => (0:R)) = 0 := by
  induction s with
  | nil => rfl
  | cons i t ih => simp only [total, ih]; grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_addScaled (s : List ι) (a : R) (u v : ι → R) :
    total s (addScaled a u v) = a * total s u + total s v := by
  induction s with
  | nil => simp [total]; grind
  | cons i t ih => simp only [total, ih, addScaled]; grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem polar_zero (e : List (ι × ι)) (h : ι → R) : polar e (fun _ => 0) h = 0 := by
  induction e with
  | nil => rfl
  | cons ij t ih => rcases ij with ⟨i,j⟩; simp [polar, ih]; grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem polar_addScaled (e : List (ι × ι)) (a : R) (u v w : ι → R) :
    polar e (addScaled a u v) w = a * polar e u w + polar e v w := by
  induction e with
  | nil => simp [polar]; grind
  | cons ij t ih => rcases ij with ⟨i,j⟩; simp only [polar, ih, addScaled]; grind

theorem combine_valid (s : List ι) (rays : List ρ) (a : ρ → R) (u y : ρ → ι → R)
    (ha : ∀ r, r ∈ rays → 0 ≤ a r) (hy : ∀ r, r ∈ rays → ValidHalf s (u r) (y r)) :
    ValidHalf s (combine rays a u) (combine rays a y) := by
  induction rays with
  | nil =>
    constructor
    · intro i; simp only [combine]; grind
    · rfl
  | cons r rest ih =>
    have ar := ha r (by simp)
    obtain ⟨hs, hm⟩ := hy r (by simp)
    obtain ⟨ts, tm⟩ := ih (fun j hj => ha j (by simp [hj])) (fun j hj => hy j (by simp [hj]))
    constructor
    · intro i
      obtain ⟨y0, yu⟩ := hs i
      obtain ⟨z0, zv⟩ := ts i
      have := OrderedRing.mul_nonneg ar y0
      have := OrderedRing.mul_nonneg ar (show 0 ≤ 2 * u r i - y r i by grind)
      simp only [combine, addScaled]
      grind
    · simp only [combine, total_addScaled, hm, tm]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem portfolio_zero (s : List ι) (e : List (ι × ι)) (rules : List κ) (wt : κ → R)
    (v : ι → R) (y : κ → ι → R) :
    portfolio s e rules wt (fun _ => 0) v (fun _ _ => 0) y = 0 := by
  unfold portfolio gap
  simp only [total_zero, polar_zero]
  have h : (fun t => wt t * (4 * 0 * total s v - 25 * 0)) = (fun _ => (0:R)) := by
    funext t; grind
  rw [h, total_zero]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem portfolio_addScaled (s : List ι) (e : List (ι × ι)) (rules : List κ) (wt : κ → R)
    (a : R) (u v w : ι → R) (x y z : κ → ι → R) :
    portfolio s e rules wt (addScaled a u v) w (fun t => addScaled a (x t) (y t)) z =
    a * portfolio s e rules wt u w x z + portfolio s e rules wt v w y z := by
  induction rules with
  | nil => simp [portfolio,total]; grind
  | cons t rest ih =>
    unfold portfolio at ih ⊢
    simp only [total, ih]
    unfold gap
    rw [total_addScaled, polar_addScaled]
    grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem portfolio_swap (s : List ι) (e : List (ι × ι)) (rules : List κ) (wt : κ → R)
    (u v : ι → R) (x y : κ → ι → R) :
    portfolio s e rules wt u v x y = portfolio s e rules wt v u y x := by
  induction rules with
  | nil => rfl
  | cons t rest ih =>
    unfold portfolio at ih ⊢
    simp only [total, ih]
    unfold gap
    rw [polar_swap e (x t) (y t)]
    grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem portfolio_combine_left (s : List ι) (e : List (ι × ι)) (rules : List κ) (wt : κ → R)
    (rays : List ρ) (a : ρ → R) (u : ρ → ι → R) (x : ρ → κ → ι → R) (v : ι → R) (y : κ → ι → R) :
    portfolio s e rules wt (combine rays a u) v (fun t => combine rays a (fun i => x i t)) y =
      total rays (fun i => a i * portfolio s e rules wt (u i) v (x i) y) := by
  induction rays with
  | nil => exact portfolio_zero s e rules wt v y
  | cons i rs ih =>
    simp only [combine, total]
    rw [portfolio_addScaled, ih]

def form (rays : List ρ) (a : ρ → R) (M : ρ → ρ → R) : R :=
  total rays (fun i => a i * total rays (fun j => a j * M i j))

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem portfolio_form (s : List ι) (e : List (ι × ι)) (rules : List κ) (wt : κ → R)
    (rays : List ρ) (a : ρ → R) (u : ρ → ι → R) (x : ρ → κ → ι → R) :
    portfolio s e rules wt (combine rays a u) (combine rays a u)
      (fun t => combine rays a (fun i => x i t)) (fun t => combine rays a (fun i => x i t)) =
      form rays a (fun i j => portfolio s e rules wt (u i) (u j) (x i) (x j)) := by
  rw [portfolio_combine_left]
  unfold form
  congr 1
  funext i
  rw [portfolio_swap,portfolio_combine_left]
  congr 2
  funext j
  rw [portfolio_swap s e rules wt (u j) (u i) (x j) (x i)]

theorem total_nonneg (rays : List ρ) (f : ρ → R) (hf : ∀ i, i ∈ rays → 0 ≤ f i) :
    0 ≤ total rays f := by
  induction rays with
  | nil => simp only [total]; grind
  | cons i rs ih =>
    have := hf i (by simp)
    have := ih (fun j hj => hf j (by simp [hj]))
    simp only [total]; grind

theorem form_nonneg (rays : List ρ) (a : ρ → R) (M : ρ → ρ → R)
    (ha : ∀ i, i ∈ rays → 0 ≤ a i) (hm : ∀ i, i ∈ rays → ∀ j, j ∈ rays → 0 ≤ M i j) :
    0 ≤ form rays a M := by
  apply total_nonneg
  intro i hi
  apply OrderedRing.mul_nonneg (ha i hi)
  apply total_nonneg
  intro j hj
  exact OrderedRing.mul_nonneg (ha j hj) (hm i hi j hj)

/-- A certificate for the full quadratic form gives one physically feasible half at this weighting. -/
theorem finite_ray_sparse_half (s : List ι) (e : List (ι × ι)) (rules : List κ) (wt : κ → R)
    (rays : List ρ) (a : ρ → R) (u : ρ → ι → R) (x : ρ → κ → ι → R)
    (ha : ∀ i, i ∈ rays → 0 ≤ a i) (hn : rules ≠ []) (hw : ∀ t, t ∈ rules → 0 < wt t)
    (hx : ∀ i, i ∈ rays → ∀ t, t ∈ rules → ValidHalf s (u i) (x i t))
    (h : 0 ≤ form rays a (fun i j => portfolio s e rules wt (u i) (u j) (x i) (x j))) :
    ∃ t, t ∈ rules ∧ ValidHalf s (combine rays a u) (combine rays a (fun i => x i t)) ∧
      25 * polar e (combine rays a (fun i => x i t)) (combine rays a (fun i => x i t)) ≤
      4 * total s (combine rays a u) * total s (combine rays a u) := by
  rw [← portfolio_form] at h
  unfold portfolio at h
  obtain ⟨t,ht,hgap⟩ := positive_weight_witness rules wt _ hn hw h
  refine ⟨t, ht, combine_valid s rays a u _ ha (fun i hi => hx i hi t ht), ?_⟩
  unfold gap at hgap
  grind

#print axioms finite_ray_sparse_half
#print axioms form_nonneg
end W113.FiniteCapacityInterpolation
