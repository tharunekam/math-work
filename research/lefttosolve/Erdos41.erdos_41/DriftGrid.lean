module

prelude
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic

@[expose] public section
namespace Erdos41.DriftGrid
open Finset
open scoped BigOperators

def square (n : ℕ) := (range n) ×ˢ (range n)

def Tile (L : ℕ) (q w : ℕ×ℕ) := q.1*L≤w.1 ∧ w.1<(q.1+1)*L ∧
  q.2*L≤w.2 ∧ w.2<(q.2+1)*L

private theorem tile_coordinate {i j w L : ℕ} (il : i*L≤w) (ih : w<(i+1)*L)
    (jl : j*L≤w) (jh : w<(j+1)*L) : i=j := by
  by_cases lt : i<j
  · have h := Nat.mul_le_mul_right L (show i+1≤j by omega)
    omega
  by_cases gt : j<i
  · have h := Nat.mul_le_mul_right L (show j+1≤i by omega)
    omega
  omega

/-- A large nonnegative weight at one site per tile gives a lower bound
for the total weight, without assuming the same corner in different tiles. -/
theorem tiled_sum (M L : ℕ) (ε : ℝ) (w : ℕ×ℕ→ℝ) (pos : ∀q,0≤w q)
    (hit : ∀q∈square M,∃x : ℕ×ℕ,Tile L q x ∧ ε≤w x) :
    (M:ℝ)^2*ε≤∑x∈square (M*L),w x := by
  classical
  let r (q : ℕ×ℕ) := if e:q∈square M then (hit q e).choose else (0,0)
  have cert (q : ℕ×ℕ) (e : q∈square M) : Tile L q (r q) ∧ ε≤w (r q) := by
    simpa only [r,dif_pos e] using (hit q e).choose_spec
  have sub : (square M).image r⊆square (M*L) := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    obtain ⟨il,ih,jl,jh⟩ := (cert q hq).1
    obtain ⟨qi,qj⟩ := mem_product.mp hq
    have a := Nat.mul_le_mul_right L (show q.1+1≤M by exact mem_range.mp qi)
    have b := Nat.mul_le_mul_right L (show q.2+1≤M by exact mem_range.mp qj)
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  have inject : Set.InjOn r (square M) := by
    intro q hq p hp eq
    have c := (cert q hq).1
    have d := (cert p hp).1
    rw [←eq] at d
    exact Prod.ext (tile_coordinate c.1 c.2.1 d.1 d.2.1)
      (tile_coordinate c.2.2.1 c.2.2.2 d.2.2.1 d.2.2.2)
  calc
    (M:ℝ)^2*ε = ∑_q∈square M,ε := by simp [square,pow_two]
    _ ≤ ∑q∈square M,w (r q) := sum_le_sum fun q hq => (cert q hq).2
    _ = ∑x∈(square M).image r,w x := (sum_image inject).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => pos x)

def dx (F : ℕ→ℕ→ℝ) (q : ℕ×ℕ) := F (q.1+1) q.2-F q.1 q.2
def dy (F : ℕ→ℕ→ℝ) (q : ℕ×ℕ) := F q.1 (q.2+1)-F q.1 q.2
def energy (F : ℕ→ℕ→ℝ) (q : ℕ×ℕ) := |dx F q|+|dy F q|
def signed (F : ℕ→ℕ→ℝ) (q : ℕ×ℕ) := dx F q+dy F q

private theorem telescope (f : ℕ→ℝ) (n : ℕ) :
    ∑i∈range n,(f (i+1)-f i)=f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; ring

theorem horizontal_boundary (F : ℕ→ℕ→ℝ) (n : ℕ) :
    (∑q∈square n,dx F q)=∑j∈range n,(F n j-F 0 j) := by
  unfold square dx
  rw [sum_product,sum_comm]
  exact sum_congr rfl fun j _ => telescope (fun i => F i j) n

theorem vertical_boundary (F : ℕ→ℕ→ℝ) (n : ℕ) :
    (∑q∈square n,dy F q)=∑i∈range n,(F i n-F i 0) := by
  unfold square dy
  rw [sum_product]
  exact sum_congr rfl fun i _ => telescope (F i) n

theorem boundary (F : ℕ→ℕ→ℝ) (n : ℕ) :
    (∑q∈square n,signed F q)=
      (∑j∈range n,(F n j-F 0 j))+(∑i∈range n,(F i n-F i 0)) := by
  unfold signed
  rw [sum_add_distrib,horizontal_boundary,vertical_boundary]

theorem line_bound (C : ℝ) (n : ℕ) (g : ℕ→ℝ) (cap : ∀j,-C≤g j ∧ g j≤C) :
    -(n:ℝ)*C≤∑j∈range n,g j ∧ (∑j∈range n,g j)≤(n:ℝ)*C := by
  have lo := sum_le_sum (s:=range n) (f:=fun _ => -C) (g:=g) (fun j _ => (cap j).1)
  have hi := sum_le_sum (s:=range n) (f:=g) (g:=fun _ => C) (fun j _ => (cap j).2)
  simpa [mul_neg,neg_mul] using And.intro lo hi

theorem signed_bound (F : ℕ→ℕ→ℝ) (C : ℝ) (bound : ∀i j,0≤F i j ∧ F i j≤C) (n : ℕ) :
    -(2*(n:ℝ)*C)≤∑q∈square n,signed F q ∧
      (∑q∈square n,signed F q)≤2*(n:ℝ)*C := by
  have x := line_bound C n (fun j => F n j-F 0 j) (by
    intro j
    obtain ⟨a,b⟩ := bound n j
    obtain ⟨c,d⟩ := bound 0 j
    constructor <;> linarith)
  have y := line_bound C n (fun i => F i n-F i 0) (by
    intro i
    obtain ⟨a,b⟩ := bound i n
    obtain ⟨c,d⟩ := bound i 0
    constructor <;> linarith)
  rw [boundary]
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  constructor <;> linarith

def rise (F : ℕ→ℕ→ℝ) (q : ℕ×ℕ) := max (dx F q) 0+max (dy F q) 0
def fall (F : ℕ→ℕ→ℝ) (q : ℕ×ℕ) := max (-(dx F q)) 0+max (-(dy F q)) 0

private theorem scalar (x : ℝ) : 2*max x 0=|x|+x := by
  by_cases h : 0≤x
  · rw [max_eq_left h,abs_of_nonneg h]; ring
  · have neg := le_of_not_ge h
    rw [max_eq_right neg,abs_of_nonpos neg]; ring

theorem directional (F : ℕ→ℕ→ℝ) (C : ℝ) (cap : ∀i j,0≤F i j ∧ F i j≤C)
    (n : ℕ) (X : ℝ) (large : X≤∑q∈square n,energy F q) :
    X-2*(n:ℝ)*C≤2*∑q∈square n,rise F q ∧
      X-2*(n:ℝ)*C≤2*∑q∈square n,fall F q := by
  have up (q : ℕ×ℕ) : 2*rise F q=energy F q+signed F q := by
    unfold rise energy signed
    linarith [scalar (dx F q),scalar (dy F q)]
  have down (q : ℕ×ℕ) : 2*fall F q=energy F q-signed F q := by
    have x := scalar (-(dx F q))
    have y := scalar (-(dy F q))
    rw [abs_neg] at x y
    unfold fall energy signed
    linarith
  have s₁ : 2*∑q∈square n,rise F q=
      (∑q∈square n,energy F q)+(∑q∈square n,signed F q) := by
    rw [mul_sum,←sum_add_distrib]
    exact sum_congr rfl (fun q _ => up q)
  have s₂ : 2*∑q∈square n,fall F q=
      (∑q∈square n,energy F q)-(∑q∈square n,signed F q) := by
    rw [mul_sum,←sum_sub_distrib]
    exact sum_congr rfl (fun q _ => down q)
  obtain ⟨l,h⟩ := signed_bound F C cap n
  constructor <;> linarith

end Erdos41.DriftGrid
#print axioms Erdos41.DriftGrid.tiled_sum
#print axioms Erdos41.DriftGrid.boundary
#print axioms Erdos41.DriftGrid.signed_bound
#print axioms Erdos41.DriftGrid.directional
