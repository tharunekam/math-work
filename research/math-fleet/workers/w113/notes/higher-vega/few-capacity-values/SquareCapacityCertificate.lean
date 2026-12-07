import FiniteCapacityInterpolation

open Std Lean.Grind W113.CapacityInterpolation W113.FiniteCapacityInterpolation
namespace W113.SquareCapacityCertificate

variable {R : Type u} {ρ : Type v}
variable [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_add (l : List ρ) (f g : ρ → R) :
    total l (fun i => f i + g i) = total l f + total l g := by
  induction l with
  | nil => simp only [total]; grind
  | cons i t ih => simp only [total, ih]; grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_scale (l : List ρ) (b : R) (f : ρ → R) :
    total l (fun i => b * f i) = b * total l f := by
  induction l with
  | nil => simp only [total]; grind
  | cons i t ih => simp only [total, ih]; grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem form_add (rays : List ρ) (a : ρ → R) (M N : ρ → ρ → R) :
    form rays a (fun i j => M i j + N i j) = form rays a M + form rays a N := by
  unfold form
  rw [← total_add]
  congr 1
  funext i
  have eq : (fun j => a j * (M i j + N i j)) = (fun j => a j * M i j + a j * N i j) := by
    funext j; grind
  rw [eq, total_add]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem form_square (rays : List ρ) (a f : ρ → R) (b : R) :
    form rays a (fun i j => b * f i * f j) = b * (total rays (fun i => a i * f i))^2 := by
  let z := total rays (fun i => a i * f i)
  have inner (i : ρ) : total rays (fun j => a j * (b * f i * f j)) = (b * f i) * z := by
    change _ = (b * f i) * total rays (fun j => a j * f j)
    rw [← total_scale]; congr 1; funext j; grind
  unfold form
  simp only [inner]
  have eq : (fun i => a i * (b * f i * z)) = (fun i => (b*z) * (a i * f i)) := by
    funext i; grind
  rw [eq, total_scale]
  change (b*z)*z = b*z^2
  grind

/-- Finitely many nonnegative entries and nonnegative multiples of real squares may be added. -/
inductive Certificate (rays : List ρ) : (ρ → ρ → R) → Prop
  | entries (M : ρ → ρ → R) (h : ∀ i, i ∈ rays → ∀ j, j ∈ rays → 0 ≤ M i j) : Certificate rays M
  | square (b : R) (f : ρ → R) (h : 0 ≤ b) : Certificate rays (fun i j => b * f i * f j)
  | sum {M N : ρ → ρ → R} (u : Certificate rays M) (v : Certificate rays N) : Certificate rays (fun i j => M i j + N i j)

theorem certificate_sound (rays : List ρ) (a : ρ → R) (ha : ∀ i, i ∈ rays → 0 ≤ a i)
    {M : ρ → ρ → R} (c : Certificate rays M) : 0 ≤ form rays a M := by
  induction c with
  | entries m h => exact form_nonneg rays a m ha h
  | square b f h =>
    rw [form_square]
    exact OrderedRing.mul_nonneg h OrderedRing.sq_nonneg
  | sum u v hu hv => rw [form_add]; grind

variable {ι : Type w} {κ : Type x}

/-- A signed portfolio gap matrix with a square-plus-nonnegative certificate gives an actual sparse half. -/
theorem square_certificate_sparse_half (s : List ι) (e : List (ι × ι)) (rules : List κ) (wt : κ → R)
    (rays : List ρ) (a : ρ → R) (u : ρ → ι → R) (x : ρ → κ → ι → R)
    (ha : ∀ i, i ∈ rays → 0 ≤ a i) (hn : rules ≠ []) (hw : ∀ t, t ∈ rules → 0 < wt t)
    (hx : ∀ i, i ∈ rays → ∀ t, t ∈ rules → ValidHalf s (u i) (x i t))
    (c : Certificate rays (fun i j => portfolio s e rules wt (u i) (u j) (x i) (x j))) :
    ∃ t, t ∈ rules ∧ ValidHalf s (combine rays a u) (combine rays a (fun i => x i t)) ∧
      25 * polar e (combine rays a (fun i => x i t)) (combine rays a (fun i => x i t)) ≤
      4 * total s (combine rays a u) * total s (combine rays a u) :=
  finite_ray_sparse_half s e rules wt rays a u x ha hn hw hx (certificate_sound rays a ha c)

#print axioms square_certificate_sparse_half
end W113.SquareCapacityCertificate
