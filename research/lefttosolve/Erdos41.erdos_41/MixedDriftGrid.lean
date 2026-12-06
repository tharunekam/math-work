module

prelude
public import DirectedGrid

@[expose] public section
namespace Erdos41.MixedDriftGrid
open Finset DriftGrid DirectedGrid
open scoped BigOperators

def oriented (s : Bool) (x : ℝ) := if s then x else -x
def corner (s : Bool) (n : ℕ) := if s then n else 0

private theorem abs_budget (s : Bool) (x δ : ℝ) (dp : 0≤δ) (bound : oriented s x≤δ) :
    |x|≤2*δ-oriented s x := by
  cases s <;> by_cases h : 0≤x
  all_goals first | rw [abs_of_nonneg h] | rw [abs_of_nonpos (le_of_not_ge h)]
  all_goals simp only [oriented,Bool.false_eq_true,if_false,if_true] at * <;> linarith

private theorem apply_sign (s : Bool) (C x : ℝ) (bound : -C≤x ∧ x≤C) :
    -C≤oriented s x := by
  cases s <;> simp [oriented] <;> obtain ⟨l,h⟩ := bound <;> linarith

private theorem sum_sign (s : Bool) (n : ℕ) (g : ℕ×ℕ→ℝ) :
    (∑q∈square n,oriented s (g q))=oriented s (∑q∈square n,g q) := by
  cases s <;> simp [oriented]

/-- Small upper bounds for the independently chosen orientations force
small total absolute variation, up to the two coordinate boundaries. -/
theorem small_energy (F : ℕ→ℕ→ℝ) (n : ℕ) (C δ : ℝ) (dp : 0≤δ)
    (cap : ∀i j,0≤F i j ∧ F i j≤C) (sx sy : Bool)
    (small : ∀q∈square (n+1),oriented sx (dx F q)≤δ ∧ oriented sy (dy F q)≤δ) :
    (∑q∈square n,energy F q)≤4*(n:ℝ)^2*δ+2*(n:ℝ)*C := by
  have dir (q : ℕ×ℕ) (hq : q∈square n) :
      energy F q≤4*δ-(oriented sx (dx F q)+oriented sy (dy F q)) := by
    obtain ⟨i,j⟩ := mem_product.mp hq
    obtain ⟨x,y⟩ := small q (mem_product.mpr
      ⟨mem_range.mpr ((mem_range.mp i).trans (Nat.lt_succ_self _)),
        mem_range.mpr ((mem_range.mp j).trans (Nat.lt_succ_self _))⟩)
    unfold energy
    linarith [abs_budget sx (dx F q) δ dp x,abs_budget sy (dy F q) δ dp y]
  have total := sum_le_sum dir
  rw [sum_sub_distrib,sum_add_distrib,sum_sign,sum_sign,horizontal_boundary,vertical_boundary] at total
  have x := line_bound C n (fun j => F n j-F 0 j) (by
    intro j
    obtain ⟨a,b⟩ := cap n j
    obtain ⟨c,d⟩ := cap 0 j
    constructor <;> linarith)
  have y := line_bound C n (fun i => F i n-F i 0) (by
    intro i
    obtain ⟨a,b⟩ := cap i n
    obtain ⟨c,d⟩ := cap i 0
    constructor <;> linarith)
  have X := apply_sign sx ((n:ℝ)*C) _ (by simpa only [neg_mul] using x)
  have Y := apply_sign sy ((n:ℝ)*C) _ (by simpa only [neg_mul] using y)
  have const : (∑_q∈square n,(4*δ))=4*(n:ℝ)^2*δ := by simp [square]; ring
  rw [const] at total
  linarith only [total,X,Y]

private theorem axis (f : ℕ→ℝ) (s : Bool) (n i : ℕ) (le : i≤n) (δ : ℝ) (dp : 0≤δ)
    (h : ∀k<n,oriented s (f (k+1)-f k)≤δ) : f (corner s n)≤f i+(n:ℝ)*δ := by
  cases s with
  | false =>
    have p := walk (fun j => -(f j)) δ 0 i (by
      intro k hk
      have e := h k (lt_of_lt_of_le hk le)
      simp only [oriented,Bool.false_eq_true,if_false,Nat.zero_add] at *
      linarith)
    simp only [corner,Bool.false_eq_true,if_false,Nat.zero_add] at *
    have lr : (i:ℝ)≤n := by exact_mod_cast le
    linarith [mul_le_mul_of_nonneg_right lr dp]
  | true =>
    have p := walk f δ i (n-i) (by
      intro k hk
      exact h (i+k) (by omega))
    rw [show i+(n-i)=n by omega] at p
    have lr : ((n-i:ℕ):ℝ)≤n := by exact_mod_cast (show n-i≤n by omega)
    change f n≤f i+(n:ℝ)*δ
    linarith [mul_le_mul_of_nonneg_right lr dp]

theorem from_corner (F : ℕ→ℕ→ℝ) (n i j : ℕ) (ix : i≤n) (jy : j≤n)
    (sx sy : Bool) (δ : ℝ) (dp : 0≤δ)
    (small : ∀q∈square (n+1),oriented sx (dx F q)≤δ ∧ oriented sy (dy F q)≤δ) :
    F (corner sx n) (corner sy n)≤F i j+2*(n:ℝ)*δ := by
  have cy : corner sy n≤n := by cases sy <;> simp [corner]
  have X := axis (fun a => F a (corner sy n)) sx n i ix δ dp (by
    intro k hk
    exact (small (k,corner sy n) (mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩)).1)
  have Y := axis (F i) sy n j jy δ dp (by
    intro k hk
    exact (small (i,k) (mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩)).2)
  linarith

end Erdos41.MixedDriftGrid
#print axioms Erdos41.MixedDriftGrid.small_energy
#print axioms Erdos41.MixedDriftGrid.from_corner
