module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace Erdos1191.EndpointTriangle

open Finset

/-- Endpoints of the positive cells of the code, with the coordinates used in H2. -/
def Mark (b : ℕ → ℕ) (x : ℕ) : Prop :=
  ∃ i, 0 < i ∧ 0 < b i ∧ (x = b i ∨ x = b i+i)

def Consistent (b : ℕ → ℕ) : Prop :=
  ∀ i j x y, 0 < i → 0 < j → 0 < b i → 0 < b j →
    (x = b i ∨ x = b i+i) → (y = b j ∨ y = b j+j) → x < y → b (y-x) = x

private theorem read_gap {b : ℕ → ℕ} (h : Consistent b) {x y : ℕ}
    (hx : Mark b x) (hy : Mark b y) (hlt : x < y) : b (y-x)=x := by
  obtain ⟨i, hi, hbi, he⟩ := hx
  obtain ⟨j, hj, hbj, hf⟩ := hy
  exact h i j x y hi hj hbi hbj he hf hlt

def triangle (E : Finset ℕ) (w : ℕ → ℕ) : ℕ :=
  ∑ x ∈ E, ∑ y ∈ E, if x < y then w x else 0

/-- A heavier earlier point pays at least half the cost of both orientations. -/
theorem double_triangle (E : Finset ℕ) (w : ℕ → ℕ) (mono : ∀ x ∈ E, ∀ y ∈ E, x ≤ y → w y ≤ w x) :
    E.card * (∑ x ∈ E, w x) ≤ (∑ x ∈ E, w x) + 2*triangle E w := by
  have point (x) (hx : x ∈ E) (y) (hy : y ∈ E) :
      w x ≤ (if x=y then w x else 0) + (if x<y then w x else 0) +
        (if y<x then w y else 0) := by
    rcases lt_trichotomy x y with lt|eq|gt
    · simp [lt,lt.ne,not_lt_of_ge lt.le]
    · simp [eq]
    · simpa [gt,gt.ne',not_lt_of_ge gt.le] using mono y hy x hx gt.le
  have both := sum_le_sum (s:=E) (fun x hx => sum_le_sum (s:=E) (fun y hy => point x hx y hy))
  have diag : (∑ x ∈ E, ∑ y ∈ E, if x=y then w x else 0) = ∑ x ∈ E, w x := by
    apply sum_congr rfl
    intro x hx
    simp [hx]
  have rev : (∑ x ∈ E, ∑ y ∈ E, if y<x then w y else 0)=triangle E w :=
    sum_comm
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id] at both
  rw [← mul_sum, diag, rev] at both
  unfold triangle at *
  omega

def value (b : ℕ → ℕ) (N : ℕ) := ∑ i ∈ Icc 1 N, Nat.sqrt (N / b i)

/-- Each positively ordered pair maps injectively to its genuine code cell.
The estimate applies to any marked finite set of diameter at most N. -/
theorem triangle_le_gap_sum (b : ℕ → ℕ) (h : Consistent b) (E : Finset ℕ) (N : ℕ)
    (w : ℕ → ℕ) (marks : ∀ x ∈ E, Mark b x)
    (diam : ∀ x ∈ E, ∀ y ∈ E, y-x ≤ N) :
    triangle E w ≤ ∑ i ∈ Icc 1 N, w (b i) := by
  let P := (E ×ˢ E).filter (fun z => z.1 < z.2)
  let gap (z : ℕ × ℕ) := z.2-z.1
  have info (z) (hz : z ∈ P) : z.1∈E ∧ z.2∈E ∧ z.1<z.2 := by
    obtain ⟨hmem,hlt⟩ := mem_filter.mp hz
    exact ⟨(mem_product.mp hmem).1,(mem_product.mp hmem).2,hlt⟩
  have read (z) (hz : z ∈ P) : b (gap z)=z.1 :=
    read_gap h (marks _ (info z hz).1) (marks _ (info z hz).2.1) (info z hz).2.2
  have inj (x) (hx : x ∈ P) (y) (hy : y ∈ P) (he : gap x=gap y) : x=y := by
    have h₁ := read x hx
    have h₂ := read y hy
    have h₃ := (info x hx).2.2
    have h₄ := (info y hy).2.2
    rw [he,h₂] at h₁
    dsimp [gap] at he
    exact Prod.ext (by omega) (by omega)
  have sub : P.image gap ⊆ Icc 1 N := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    have hz₂ := (info z hz).2.2
    have hN := diam z.1 (info z hz).1 z.2 (info z hz).2.1
    exact mem_Icc.mpr (by dsimp [gap]; omega)
  have tri : triangle E w = ∑ z ∈ P, w z.1 := by
    rw [triangle, show P = (E ×ˢ E).filter (fun z => z.1<z.2) from rfl, sum_filter, sum_product]
  calc
    _ = ∑ z ∈ P, w (b (gap z)) := tri.trans (sum_congr rfl (fun z hz => by rw [read z hz]))
    _ = ∑ i ∈ P.image gap, w (b i) := (sum_image (f := fun d => w (b d)) inj).symm
    _ ≤ ∑ i ∈ Icc 1 N, w (b i) := sum_le_sum_of_subset_of_nonneg sub (by intros; exact Nat.zero_le _)

/-- The weighted triangle is charged to actual positive labels in H2. -/
theorem triangle_le_value (b : ℕ → ℕ) (h : Consistent b) (E : Finset ℕ) (N : ℕ)
    (marks : ∀ x ∈ E, Mark b x ∧ x ≤ N) :
    triangle E (fun x => Nat.sqrt (N/x)) ≤ value b N :=
  triangle_le_gap_sum b h E N _ (fun x hx => (marks x hx).1)
    (fun x _ y hy => (Nat.sub_le y x).trans (marks y hy).2)

/-- The Sidon capacity of an arbitrary translated interval follows by charging
both point orientations at unit weight. -/
theorem interval_capacity (b : ℕ → ℕ) (h : Consistent b) (E : Finset ℕ) (L : ℕ)
    (marks : ∀ x ∈ E, Mark b x) (diam : ∀ x ∈ E, ∀ y ∈ E, y-x ≤ L) :
    E.card^2 ≤ E.card + 2*L := by
  have tri := triangle_le_gap_sum b h E L (fun _ => 1) marks diam
  have dbl := double_triangle E (fun _ => 1) (by intros; rfl)
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_one, Nat.card_Icc] at tri dbl
  rw [pow_two]
  omega

noncomputable def markPrefix (b : ℕ → ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter (Mark b)

theorem in_prefix {b N x} : x ∈ markPrefix b N ↔ (1 ≤ x ∧ x ≤ N) ∧ Mark b x := by
  classical
  simp only [markPrefix,mem_filter,mem_Icc]

/-- Reindex each nonzero-weight cell by its ordered pair of actual marks. -/
theorem value_rows (b : ℕ → ℕ) (h : Consistent b) (N : ℕ) :
    value b N = ∑ x ∈ markPrefix b N,
      ((markPrefix b (2*N)).filter (fun y => x<y ∧ y≤x+N)).card * Nat.sqrt (N/x) := by
  classical
  let w (x : ℕ) := Nat.sqrt (N/x)
  let E := markPrefix b N
  let G := markPrefix b (2*N)
  let P := (E ×ˢ G).filter (fun z => z.1 < z.2 ∧ z.2 ≤ z.1+N)
  let D := (Icc 1 N).filter (fun i => 0 < b i ∧ b i ≤ N)
  let q (i : ℕ) : ℕ × ℕ := (b i,b i+i)
  have pick : value b N = ∑ i ∈ D, w (b i) := by
    rw [value,show D = (Icc 1 N).filter (fun i => 0 < b i ∧ b i ≤ N) from rfl,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases cond : 0 < b i ∧ b i ≤ N
    · simp [cond,w]
    · rw [if_neg cond]
      by_cases zero : b i = 0
      · simp [zero]
      · rw [Nat.div_eq_of_lt (by omega : N < b i), Nat.sqrt_zero]
  have inj (i) (_ : i∈D) (j) (_ : j∈D) (e : q i=q j) : i=j := by
    have e₁ := congrArg Prod.fst e
    have e₂ := congrArg Prod.snd e
    dsimp [q] at e₁ e₂
    omega
  have image_eq : D.image q = P := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      obtain ⟨horiz,hb,hbN⟩ := mem_filter.mp hi
      obtain ⟨ipos,iN⟩ := mem_Icc.mp horiz
      have a : Mark b (b i) := ⟨i,ipos,hb,Or.inl rfl⟩
      have c : Mark b (b i+i) := ⟨i,ipos,hb,Or.inr rfl⟩
      change (b i,b i+i) ∈ (E ×ˢ G).filter _
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨in_prefix.mpr ⟨⟨hb,hbN⟩,a⟩,in_prefix.mpr ⟨⟨by omega,by omega⟩,c⟩⟩,?_⟩
      change b i < b i+i ∧ b i+i ≤ b i+N
      omega
    · intro hz
      obtain ⟨hp,lt,hi⟩ := mem_filter.mp hz
      obtain ⟨hx,hy⟩ := mem_product.mp hp
      obtain ⟨⟨lo,xN⟩,xm⟩ := in_prefix.mp hx
      have read := read_gap h xm (in_prefix.mp hy).2 lt
      apply mem_image.mpr
      refine ⟨z.2-z.1,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩,?_⟩
      · rw [read]; exact ⟨lo,xN⟩
      · apply Prod.ext <;> dsimp [q] <;> omega
  calc
    value b N = ∑ i ∈ D, w (b i) := pick
    _ = ∑ p ∈ D.image q, w p.1 := (sum_image (f := fun p : ℕ × ℕ => w p.1) inj).symm
    _ = ∑ x ∈ E, (G.filter (fun y => x<y ∧ y≤x+N)).card*w x := by
      rw [image_eq, show P = (E ×ˢ G).filter (fun z => z.1 < z.2 ∧ z.2 ≤ z.1+N) from rfl, sum_filter,sum_product]
      apply sum_congr rfl
      intro x _
      rw [← sum_filter]
      simp

/-- The lower triangle and upper rectangle refer to precisely the endpoint set
of the integer code; an unrelated generating Sidon set is unnecessary. -/
theorem sandwich (b : ℕ → ℕ) (h : Consistent b) (N : ℕ) :
    let E := markPrefix b N
    let W := ∑ x ∈ E, Nat.sqrt (N/x)
    E.card * W ≤ W + 2*value b N ∧ value b N ≤ (markPrefix b (2*N)).card*W := by
  classical
  intro E W
  let w (x : ℕ) := Nat.sqrt (N/x)
  change E.card * (∑ x ∈ E, w x) ≤ (∑ x ∈ E, w x) + 2*value b N ∧ _
  constructor
  · have mono (x) (hx : x ∈ E) (y) (_hy : y ∈ E) (hxy : x ≤ y) : w y ≤ w x := by
      apply Nat.sqrt_le_sqrt
      apply (Nat.le_div_iff_mul_le (in_prefix.mp hx).1.1).mpr
      exact (Nat.mul_le_mul_left (N/y) hxy).trans (Nat.div_mul_le_self N y)
    have lo := double_triangle E w mono
    have tri := triangle_le_value b h E N (fun x hx => ⟨(in_prefix.mp hx).2,(in_prefix.mp hx).1.2⟩)
    change triangle E w ≤ value b N at tri
    omega
  · rw [value_rows b h N]
    change (∑ x ∈ E, ((markPrefix b (2*N)).filter (fun y => x<y ∧ y≤x+N)).card*w x) ≤
      (markPrefix b (2*N)).card * (∑ x ∈ E, w x)
    rw [mul_sum]
    exact sum_le_sum (fun x _ => Nat.mul_le_mul_right _ (card_filter_le _ _))

end Erdos1191.EndpointTriangle

#print axioms Erdos1191.EndpointTriangle.double_triangle
#print axioms Erdos1191.EndpointTriangle.triangle_le_value

#print axioms Erdos1191.EndpointTriangle.sandwich

#print axioms Erdos1191.EndpointTriangle.value_rows

#print axioms Erdos1191.EndpointTriangle.interval_capacity
