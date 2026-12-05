prelude
import RamseyTripleEnergy
import Init.Data.Int.Pow

namespace Erdos77InducedBias
open Erdos77TripleEnergy

theorem sum_mono {n : Nat} {f g : Nat → Int} (le : ∀ i, i<n → f i≤g i) :
    total n f≤total n g := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    exact Int.add_le_add (ih (fun i hi => le i (by omega))) (le n (by omega))

theorem cancel_pos {m x y : Int} (h : m*x≤m*y) (hm : 0<m) : x≤y := by
  apply Classical.byContradiction
  intro ne
  have strict : y<x := by omega
  have bad:=Int.mul_lt_mul_of_pos_left strict hm
  omega

private theorem sum_sub (n : Nat) (f g : Nat → Int) :
    total n (fun i => f i-g i)=total n f-total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

private theorem square_nonneg (a : Int) : 0≤a*a := by
  simpa only [Int.pow_succ,Int.pow_zero,Int.one_mul] using Int.sq_nonneg a

/-- Integer finite-sum Cauchy–Schwarz for a vector and the all-ones vector. -/
theorem sum_square_bound (n : Nat) (f : Nat → Int) :
    total n f * total n f ≤ (n:Int)*total n (fun i => f i*f i) := by
  by_cases zero : n=0
  · subst n; exact Int.le_refl _
  let N : Int:=n
  let s:=total n f
  let z (i : Nat) := (N*f i-s)*(N*f i-s)
  have nonneg : 0≤total n z := by
    have h:=sum_mono (n:=n) (f:=fun _ => (0:Int)) (g:=z) (fun i _ => square_nonneg _)
    simpa only [total_constant,Int.mul_zero] using h
  have eq (i : Nat) : z i=(N*N)*(f i*f i)-(N*s)*f i-(N*s)*f i+s*s := by
    dsimp only [z]
    simp only [Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  rw [funext eq,total_add,sum_sub,sum_sub,total_scale,total_scale,total_constant] at nonneg
  change 0≤(N*N)*total n (fun i => f i*f i)-(N*s)*s-(N*s)*s+N*(s*s) at nonneg
  simp only [Int.mul_assoc] at nonneg
  have bound : N*(s*s) ≤ N*(N*total n (fun i => f i*f i)) := by omega
  exact cancel_pos bound (show 0<N by dsimp [N]; omega)

private theorem energy_to_bias {N g s e : Int} (Npos : 0<N) (root : g*g=N)
    (h : (g*s+g*s)*(g*s+g*s) ≤ N*(N*s+g*e+g*e+N*s)) :
    s*(2*s-N) ≤ g*e := by
  have pair : (g*s)*(g*s)=N*(s*s) := by rw [←root,Int.mul_assoc,Int.mul_left_comm s g,←Int.mul_assoc]
  have bound : N*(s*s+s*s+s*s+s*s) ≤ N*(N*s+g*e+g*e+N*s) := by
    calc
      _ = N*(s*s)+N*(s*s)+N*(s*s)+N*(s*s) := by simp only [Int.mul_add]
      _ = (g*s+g*s)*(g*s+g*s) := by simp only [Int.add_mul,Int.mul_add,pair]; omega
      _ ≤ _ := h
  have lo := cancel_pos bound Npos
  have dbl : s*(2*s-N)=s*s+s*s-N*s := by
    rw [Int.mul_sub,Int.mul_left_comm,Int.mul_comm s N]
    omega
  omega

/-- Weighted color sum of the induced square, including its diagonal entries. -/
def inducedSum (n : Nat) (a : Nat → Nat → Int) (v : Nat → Int) : Int :=
  total n (fun i => v i*correlation n a v i)

/-- A regular square orthogonal table of order n=g² forces a positive induced
signed sum on every subset of size greater than n/2. This integer bound uses
the exact cardinality of the subset and includes all diagonal terms. -/
theorem induced_sum_lower {n : Nat} (hn : 0<n) (a : Nat → Nat → Int) (g : Int) (root : g*g=(n:Int))
    (col : ∀ j, j<n → total n (fun i => a i j)=g)
    (gram : ∀ i, i<n → ∀ j, j<n →
      total n (fun x => a x i*a x j)=if i=j then (n:Int) else 0)
    (v : Nat → Int) (mask : ∀i, i<n → v i=0 ∨ v i=1) :
    let s:=total n v
    s*(2*s-(n:Int)) ≤ g*inducedSum n a v := by
  let N : Int:=n
  let s:=total n v
  let e:=inducedSum n a v
  let r:=correlation n a v
  have v2 : total n (fun i => v i*v i)=s := by
    apply total_congr
    intro i hi
    rcases mask i hi with h|h <;> rw [h] <;> rfl
  have r2 : total n (fun i => r i*r i)=N*s := by
    rw [show total n (fun i => r i*r i)=N*total n (fun i => v i*v i) from correlation_energy n a v gram,v2]
  have col_weight (j : Nat) (hj : j<n) : total n (fun i => a i j*v j)=g*v j := by
    calc
      _ = total n (fun i => v j*a i j) := congrArg (total n) (funext fun i => Int.mul_comm _ _)
      _ = v j*g := by rw [total_scale,col j hj]
      _ = _ := Int.mul_comm _ _
  have sumr : total n r=g*s := by
    change total n (fun i => total n (fun j => a i j*v j))=_
    rw [total_comm]
    exact (total_congr col_weight).trans (total_scale n g v)
  let y (i : Nat):=r i+g*v i
  have totaly : total n y=g*s+g*s := by
    change total n (fun i => r i+g*v i)=_
    rw [total_add,total_scale,sumr]
  have point (i : Nat) : y i*y i=r i*r i+g*(v i*r i)+g*(v i*r i)+(g*g)*(v i*v i) := by
    dsimp only [y]
    simp only [Int.mul_add,Int.mul_comm,Int.mul_left_comm]
    omega
  have totaly2 : total n (fun i => y i*y i)=N*s+g*e+g*e+N*s := by
    rw [funext point,total_add,total_add,total_add,total_scale,total_scale,r2,v2,root]
    rfl
  have bound := sum_square_bound n y
  rw [totaly,totaly2] at bound
  exact energy_to_bias (by omega) root bound

/-- Restricted signed row sum with the row's own column excluded. -/
def offdiag (n : Nat) (a : Nat → Nat → Int) (v : Nat → Int) (i : Nat) : Int :=
  total n (fun j => if i=j then 0 else a i j*v j)

theorem row_split {n : Nat} (a : Nat → Nat → Int) (v : Nat → Int) {i : Nat} (hi : i<n) :
    correlation n a v i=offdiag n a v i+a i i*v i := by
  have pt (j : Nat) (_ : j<n) : a i j*v j =
      (if i=j then 0 else a i j*v j)+(if i=j then a i i*v i else 0) := by
    by_cases h : i=j
    · subst j; simp
    · simp [h]
  have h:=total_congr pt
  rw [total_add,total_single,if_pos hi] at h
  exact h

/-- If every selected row has off-diagonal sum at most B, a nonempty subset
has cardinality 2s ≤ n+g(B+1). The unit allowance comes from the diagonal. -/
theorem order_under_offdiag_cap {n : Nat} (hn : 0<n) (a : Nat → Nat → Int) (g B : Int)
    (gp : 0≤g) (root : g*g=(n:Int)) (col : ∀ j, j<n → total n (fun i => a i j)=g)
    (gram : ∀ i, i<n → ∀ j, j<n →
      total n (fun x => a x i*a x j)=if i=j then (n:Int) else 0)
    (diag : ∀i, i<n → a i i≤1) (v : Nat → Int) (mask : ∀i, i<n → v i=0 ∨ v i=1)
    (nonempty : 0<total n v) (cap : ∀i, i<n → v i=1 → offdiag n a v i≤B) :
    2*total n v ≤ (n:Int)+g*(B+1) := by
  let s:=total n v
  let e:=inducedSum n a v
  have low : s*(2*s-(n:Int))≤g*e := induced_sum_lower hn a g root col gram v mask
  have up : e≤(B+1)*s := by
    calc
      _ ≤ total n (fun i => (B+1)*v i) := by
        apply sum_mono
        intro i hi
        rcases mask i hi with h|h
        · rw [h,Int.zero_mul,Int.mul_zero]
          exact Int.le_refl _
        · have split:=row_split a v hi
          have bound:=cap i hi h
          have diagonal:=diag i hi
          rw [h,Int.mul_one] at split
          rw [h,Int.one_mul,Int.mul_one]
          omega
      _ = _ := total_scale n _ v
  have scaled:=Int.mul_le_mul_of_nonneg_left up gp
  have eq : g*((B+1)*s)=s*(g*(B+1)) := by rw [←Int.mul_assoc,Int.mul_comm _ s]
  rw [eq] at scaled
  have left:=cancel_pos (Int.le_trans low scaled) nonempty
  omega

end Erdos77InducedBias

#print axioms Erdos77InducedBias.sum_square_bound
#print axioms Erdos77InducedBias.induced_sum_lower

#print axioms Erdos77InducedBias.row_split
#print axioms Erdos77InducedBias.order_under_offdiag_cap
