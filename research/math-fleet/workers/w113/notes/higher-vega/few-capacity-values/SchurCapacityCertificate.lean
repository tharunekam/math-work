import SquareCapacityCertificate

open Std Lean.Grind W113.CapacityInterpolation W113.FiniteCapacityInterpolation
open W113.SquareCapacityCertificate
namespace W113.SchurCapacityCertificate

variable {R : Type u} {ρ : Type v}
variable [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def linear (l : List ρ) (a b : ρ → R) := total l (fun i => a i * b i)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem form_scale (l : List ρ) (a : ρ → R) (c : R) (M : ρ → ρ → R) :
    form l a (fun i j => c * M i j) = c * form l a M := by
  unfold form
  rw [← total_scale]
  congr 1
  funext i
  have eq : (fun j => a j * (c * M i j)) = (fun j => c * (a j * M i j)) := by funext j; grind
  rw [eq,total_scale]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem form_cons (k : ρ) (l : List ρ) (a : ρ → R) (M : ρ → ρ → R)
    (sym : ∀ i j, M i j = M j i) :
    form (k :: l) a M = M k k * (a k)^2 + 2 * a k * linear l a (M k) + form l a M := by
  unfold form linear
  simp only [total]
  have eq : (fun i => a i * (a k * M i k + total l (fun j => a j * M i j))) =
      (fun i => a k * (a i * M k i) + a i * total l (fun j => a j * M i j)) := by
    funext i
    rw [sym i k]
    grind
  rw [eq,total_add,total_scale]
  grind

theorem linear_mono (l : List ρ) (a b c : ρ → R)
    (ha : ∀ i, i ∈ l → 0 ≤ a i) (hle : ∀ i, i ∈ l → b i ≤ c i) :
    linear l a b ≤ linear l a c := by
  have h := total_nonneg l (fun i => a i * (c i-b i)) (fun i hi =>
    OrderedRing.mul_nonneg (ha i hi) (show 0 ≤ c i-b i by have := hle i hi; grind))
  have eq : (fun i => a i*c i) = (fun i => a i*b i + a i*(c i-b i)) := by funext i; grind
  unfold linear
  rw [eq,total_add]
  grind

theorem form_mono (l : List ρ) (a : ρ → R) (M N : ρ → ρ → R)
    (ha : ∀ i, i ∈ l → 0 ≤ a i) (h : ∀ i, i ∈ l → ∀ j, j ∈ l → M i j ≤ N i j) :
    form l a M ≤ form l a N := by
  have hn := form_nonneg l a (fun i j => N i j - M i j) ha (by
    intro i hi j hj
    have := h i hi j hj
    grind)
  have eq : N = (fun i j => M i j + (N i j-M i j)) := by funext i j; grind
  calc
    form l a M ≤ form l a M + form l a (fun i j => N i j-M i j) := by grind
    _ = form l a (fun i j => M i j + (N i j-M i j)) := (form_add l a M _).symm
    _ = form l a N := congrArg (form l a) eq.symm

/-- One exact square completion, allowing any componentwise lower bound for the remaining block. -/
theorem schur_step (k : ρ) (l : List ρ) (a b : ρ → R) (M T : ρ → ρ → R) (scale : R)
    (sym : ∀ i j, M i j = M j i) (dpos : 0 < M k k) (sp : 0 ≤ scale)
    (ha : ∀ i, i ∈ k :: l → 0 ≤ a i) (cross : ∀ i, i ∈ l → b i ≤ M k i)
    (bound : ∀ i, i ∈ l → ∀ j, j ∈ l → scale*T i j + b i*b j ≤ M k k*M i j)
    (replay : 0 ≤ form l a T) : 0 ≤ form (k :: l) a M := by
  have htail : ∀ i, i ∈ l → 0 ≤ a i := fun i hi => ha i (by simp [hi])
  have hk := ha k (by simp)
  have cm := linear_mono l a b (M k) htail cross
  have fm := form_mono l a (fun i j => scale*T i j+b i*b j) (fun i j => M k k*M i j) htail bound
  have hsq : form l a (fun i j => b i*b j) = (linear l a b)^2 := by
    have h := form_square l a b (1:R)
    have eq : (fun i j => (1:R)*b i*b j) = (fun i j => b i*b j) := by funext i j; grind
    rw [eq] at h
    unfold linear
    grind
  rw [form_add,form_scale,hsq,form_scale] at fm
  have nonneg := OrderedRing.mul_nonneg sp replay
  have dd : 0 ≤ M k k := by grind
  have dx := OrderedRing.mul_nonneg dd hk
  have diff := OrderedRing.mul_nonneg dx (show 0 ≤ linear l a (M k)-linear l a b by grind)
  have sq := OrderedRing.sq_nonneg (a := M k k * a k + linear l a b)
  rw [form_cons k l a M sym]
  by_cases goal : 0 ≤ M k k * (a k)^2 + 2 * a k * linear l a (M k) + form l a M
  · exact goal
  · have neg := OrderedRing.mul_neg_of_pos_of_neg dpos
       (show M k k * (a k)^2 + 2 * a k * linear l a (M k) + form l a M < 0 by grind)
    grind

/-- A terminal square certificate or a finite sequence of checked eliminations. -/
inductive Elimination : (l : List ρ) → (ρ → ρ → R) → Prop
  | terminal {l M} (c : Certificate l M) : Elimination l M
  | discard {l k M} (s : ∀ i j, M i j = M j i) (d : 0 ≤ M k k)
      (c : ∀ i, i ∈ l → 0 ≤ M k i) (rest : Elimination l M) : Elimination (k :: l) M
  | pivot {l k M T} (b : ρ → R) (scale : R) (s : ∀ i j, M i j = M j i)
      (d : 0 < M k k) (w : 0 ≤ scale) (c : ∀ i, i ∈ l → b i ≤ M k i)
      (h : ∀ i, i ∈ l → ∀ j, j ∈ l → scale*T i j + b i*b j ≤ M k k*M i j)
      (rest : Elimination l T) : Elimination (k :: l) M

theorem elimination_sound {l : List ρ} {M : ρ → ρ → R} (cert : Elimination l M)
    (a : ρ → R) (ha : ∀ i, i ∈ l → 0 ≤ a i) : 0 ≤ form l a M := by
  induction cert with
  | terminal c => exact certificate_sound _ a ha c
  | discard s d c rest ih =>
    rename_i tail k M
    have pos : ∀ i, i ∈ tail → 0 ≤ a i := fun i hi => ha i (by simp [hi])
    have v := ih pos
    have x := ha k (by simp)
    have y : 0 ≤ linear tail a (M k) := total_nonneg _ _ (fun i hi => OrderedRing.mul_nonneg (pos i hi) (c i hi))
    have u := OrderedRing.mul_nonneg d (OrderedRing.sq_nonneg (a := a k))
    have z := OrderedRing.mul_nonneg x y
    rw [form_cons k tail a M s]
    grind
  | pivot b scale s d w c h rest ih =>
    exact schur_step _ _ a b _ _ scale s d w ha c h (ih (fun i hi => ha i (by simp [hi])))

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem form_diagonal_scale (l : List ρ) (a d : ρ → R) (M : ρ → ρ → R) :
    form l a (fun i j => d i * d j * M i j) = form l (fun i => a i*d i) M := by
  unfold form
  congr 1
  funext i
  have eq : (fun j => a j * (d i*d j*M i j)) = (fun j => d i * ((a j*d j)*M i j)) := by funext j; grind
  rw [eq,total_scale]
  grind

variable {ι : Type w} {κ : Type x}

/-- Signed and rounded ray-pair bounds can be checked after positive changes of scale. -/
theorem rounded_schur_sparse_half (s : List ι) (e : List (ι × ι)) (rules : List κ) (wt : κ → R)
    (rays : List ρ) (a d : ρ → R) (u : ρ → ι → R) (x : ρ → κ → ι → R)
    (ha : ∀ i, i ∈ rays → 0 ≤ a i) (hd : ∀ i, i ∈ rays → 0 ≤ d i)
    (hn : rules ≠ []) (hw : ∀ t, t ∈ rules → 0 < wt t)
    (hx : ∀ i, i ∈ rays → ∀ t, t ∈ rules → ValidHalf s (u i) (x i t))
    (raw base : R) (hr : 0 < raw) (hb : 0 ≤ base) (T : ρ → ρ → R)
    (cert : Elimination rays T)
    (lower : ∀ i, i ∈ rays → ∀ j, j ∈ rays →
      base * (d i*d j*T i j) ≤ raw * portfolio s e rules wt (u i) (u j) (x i) (x j)) :
    ∃ t, t ∈ rules ∧ ValidHalf s (combine rays a u) (combine rays a (fun i => x i t)) ∧
      25 * polar e (combine rays a (fun i => x i t)) (combine rays a (fun i => x i t)) ≤
      4 * total s (combine rays a u) * total s (combine rays a u) := by
  apply finite_ray_sparse_half s e rules wt rays a u x ha hn hw hx
  have monotone := form_mono rays a _ _ ha lower
  rw [form_scale,form_scale,form_diagonal_scale] at monotone
  have pos := elimination_sound cert (fun i => a i*d i) (fun i hi => OrderedRing.mul_nonneg (ha i hi) (hd i hi))
  have margin := OrderedRing.mul_nonneg hb pos
  by_cases h : 0 ≤ form rays a (fun i j => portfolio s e rules wt (u i) (u j) (x i) (x j))
  · exact h
  · have := OrderedRing.mul_neg_of_pos_of_neg hr (show form rays a (fun i j => portfolio s e rules wt (u i) (u j) (x i) (x j)) < 0 by grind)
    grind

#print axioms elimination_sound
#print axioms rounded_schur_sparse_half
end W113.SchurCapacityCertificate
