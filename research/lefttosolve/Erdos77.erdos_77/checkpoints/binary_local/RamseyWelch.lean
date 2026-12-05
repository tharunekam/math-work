prelude
import RamseyInducedBias

namespace Erdos77Welch

open Erdos77TripleEnergy (total total_congr total_add total_comm total_single total_constant product_totals)
open Erdos77InducedBias (sum_mono cancel_pos)

def dot (n : Nat) (f g : Nat → Int) : Int := total n (fun x => f x*g x)

private theorem swap_two (a b c : Nat) (f : Nat → Nat → Nat → Int) :
    total a (fun i => total b (fun j => total c (f i j))) =
    total b (fun j => total c (fun k => total a (fun i => f i j k))) := by
  rw [total_comm a b]
  apply total_congr
  intro j _
  exact total_comm a c (fun i k => f i j k)

/-- The squared Frobenius norms of the row Gram and column Gram matrices agree
for an arbitrary rectangular integer matrix. -/
theorem gram_energy (m n : Nat) (a : Nat → Nat → Int) :
    total m (fun i => total m (fun j => dot n (a i) (a j)*dot n (a i) (a j))) =
    total n (fun x => total n (fun y => dot m (fun i => a i x) (fun i => a i y)*
      dot m (fun i => a i x) (fun i => a i y))) := by
  let F (i j x y : Nat) := (a i x*a j x)*(a i y*a j y)
  calc
    _ = total m (fun i => total m (fun j => total n (fun x => total n (F i j x)))) := by
      apply total_congr
      intro i _
      apply total_congr
      intro j _
      exact product_totals n (fun x => a i x*a j x)
    _ = total m (fun i => total n (fun x => total n (fun y => total m (fun j => F i j x y)))) := by
      apply total_congr
      intro i _
      exact swap_two m n n (F i)
    _ = total n (fun x => total n (fun y => total m (fun i => total m (fun j => F i j x y)))) :=
      swap_two m n n (fun i x y => total m (fun j => F i j x y))
    _ = _ := by
      apply total_congr
      intro x _
      apply total_congr
      intro y _
      rw [show dot m (fun i => a i x) (fun i => a i y)*dot m (fun i => a i x) (fun i => a i y)=_
        from product_totals m (fun i => a i x*a i y)]
      apply total_congr
      intro i _
      apply total_congr
      intro j _
      simp only [F,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]

private theorem self_dot {n : Nat} {f : Nat → Int}
    (sign : ∀i, i<n → f i=1 ∨ f i= -1) : dot n f f=(n:Int) := by
  calc
    _ = total n (fun _ => 1) := by
      apply total_congr
      intro i hi
      rcases sign i hi with h|h <;> rw [h] <;> rfl
    _ = _ := by rw [total_constant,Int.mul_one]

private theorem square_nonneg (z : Int) : 0≤z*z := by
  simpa only [Int.pow_succ,Int.pow_zero,Int.one_mul] using Int.sq_nonneg z

/-- Integer Welch bound. If all off-diagonal squared row correlations of an
m-by-n sign table are at most T, then n*m ≤ n²+(m−1)T. -/
theorem rectangular_bound {m n : Nat} (hm : 0<m) (a : Nat → Nat → Int) (T : Int)
    (sign : ∀i, i<m → ∀x, x<n → a i x=1 ∨ a i x= -1)
    (cap : ∀i, i<m → ∀j, j<m → i≠j → dot n (a i) (a j)*dot n (a i) (a j)≤T) :
    (n:Int)*(m:Int)≤(n:Int)*(n:Int)+((m:Int)-1)*T := by
  let R (i j : Nat) := dot n (a i) (a j)
  let C (x y : Nat) := dot m (fun i => a i x) (fun i => a i y)
  let N : Int:=n
  let M : Int:=m
  let B := N*N+(M-1)*T
  have rows (i : Nat) (hi : i<m) : total m (fun j => R i j*R i j)≤B := by
    have d : R i i=N := self_dot (sign i hi)
    have point (j : Nat) (hj : j<m) : R i j*R i j ≤ T+(if i=j then N*N-T else 0) := by
      by_cases eq : i=j
      · subst j; rw [if_pos rfl,d]; omega
      · rw [if_neg eq,Int.add_zero]
        exact cap i hi j hj eq
    have h := sum_mono point
    rw [total_add,total_constant,total_single,if_pos hi] at h
    dsimp only [B]
    rw [Int.sub_mul,Int.one_mul]
    omega
  have cols (x : Nat) (hx : x<n) : M*M≤total n (fun y => C x y*C x y) := by
    have d : C x x=M := self_dot (fun i hi => sign i hi x hx)
    have point (y : Nat) (_ : y<n) : (if x=y then M*M else 0) ≤ C x y*C x y := by
      by_cases eq : x=y
      · subst y; rw [if_pos rfl,d]; exact Int.le_refl _
      · rw [if_neg eq]
        exact square_nonneg _
    have h:=sum_mono point
    rwa [total_single,if_pos hx] at h
  have lo:=sum_mono cols
  have hi:=sum_mono rows
  rw [total_constant] at lo hi
  have id : total m (fun i => total m (fun j => R i j*R i j)) =
      total n (fun x => total n (fun y => C x y*C x y)) := gram_energy m n a
  rw [id] at hi
  have combined : N*(M*M)≤M*B := Int.le_trans lo hi
  have comm : M*(N*M)=N*(M*M) := Int.mul_left_comm _ _ _
  rw [←comm] at combined
  exact cancel_pos combined (Int.ofNat_lt.mpr hm)

theorem large_correlation {m n : Nat} (hm : 0<m) (a : Nat → Nat → Int) (T : Int)
    (sign : ∀i, i<m → ∀x, x<n → a i x=1 ∨ a i x= -1)
    (gap : (n:Int)*(n:Int)+((m:Int)-1)*T<(n:Int)*(m:Int)) :
    ∃ i, i<m ∧ ∃ j, j<m ∧ i≠j ∧ T<dot n (a i) (a j)*dot n (a i) (a j) := by
  apply Classical.byContradiction
  intro no
  have cap (i : Nat) (hi : i<m) (j : Nat) (hj : j<m) (ne : i≠j) :
      dot n (a i) (a j)*dot n (a i) (a j)≤T := by
    by_cases h : T<dot n (a i) (a j)*dot n (a i) (a j)
    · exact (no ⟨i,hi,j,hj,ne,h⟩).elim
    · omega
  have h:=rectangular_bound hm a T sign cap
  omega

end Erdos77Welch

#print axioms Erdos77Welch.gram_energy
#print axioms Erdos77Welch.rectangular_bound
#print axioms Erdos77Welch.large_correlation
