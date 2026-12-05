import Mathlib.Tactic

namespace Erdos132.HorizontalRuler

/-- Integer speeds for n sites. The high base-n² digit of a mark difference
recovers the index difference and the low digit recovers the square difference. -/
def mark (n i : ℕ) : ℕ := n^2*i+i^2

theorem strictMono (n : ℕ) : StrictMono (mark n) := by
  intro i j ij
  apply add_lt_add_of_le_of_lt (Nat.mul_le_mul_left (n^2) ij.le)
  exact Nat.pow_lt_pow_left ij (by decide)

theorem below_cube (n : ℕ) (i : Fin n) : mark n i.val < n^3 := by
  have sq : i.val^2 < n^2 := Nat.pow_lt_pow_left i.isLt (by decide)
  have bound := Nat.mul_le_mul_left (n^2) (show i.val+1 ≤ n by omega)
  calc
    mark n i.val < n^2*(i.val+1) := by simp only [mark,Nat.mul_add,Nat.mul_one]; omega
    _ ≤ n^2*n := bound
    _ = n^3 := by ring

private theorem split (n i j : ℕ) (ij : i < j) :
    mark n j-mark n i = (j-i)*n^2+(j^2-i^2) := by
  have I := Nat.sub_add_cancel ij.le
  have squares : i^2 ≤ j^2 := (Nat.pow_lt_pow_left ij (by decide : 2 ≠ 0)).le
  have S := Nat.sub_add_cancel squares
  have mult : n^2*((j-i)+i)=n^2*j := congrArg (fun t : ℕ => n^2*t) I
  have eq : mark n j = mark n i + ((j-i)*n^2+(j^2-i^2)) := by
    dsimp only [mark]
    nlinarith only [mult,S]
  omega

private theorem digits {m a b c d : ℕ} (rb : b<m) (rd : d<m) (eq : a*m+b=c*m+d) :
    a=c ∧ b=d := by
  have bound {u v r s : ℕ} (rem : r<m) (sum : u*m+r=v*m+s) : v≤u := by
    by_contra! smaller
    have step := Nat.mul_le_mul_right m (show u+1≤v by omega)
    have left : u*m+r < (u+1)*m := by simp only [Nat.add_mul,Nat.one_mul]; omega
    omega
  have same := le_antisymm (bound rd eq.symm) (bound rb eq)
  rw [same] at eq
  exact ⟨same,Nat.add_left_cancel eq⟩

private theorem indices {i j k l : ℕ} (ij : i<j) (kl : k<l) (gap : j-i=l-k)
    (square_gap : j^2-i^2=l^2-k^2) : i=k ∧ j=l := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ij.le
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le kl.le
  have same : u=v := by omega
  subst v
  have positive : u≠0 := by omega
  have expand (x : ℕ) : (x+u)^2-x^2 = u*(2*x+u) := by
    have eq : (x+u)^2 = u*(2*x+u)+x^2 := by ring
    omega
  rw [expand,expand] at square_gap
  have sums := mul_left_cancel₀ positive square_gap
  constructor <;> omega

theorem gap_injective (n : ℕ) {i j k l : Fin n} (ij : i<j) (kl : k<l)
    (equal : mark n j.val - mark n i.val = mark n l.val - mark n k.val) : i=k ∧ j=l := by
  rw [split n i.val j.val ij,split n k.val l.val kl] at equal
  have small (a b : Fin n) : b.val^2-a.val^2<n^2 :=
    (Nat.sub_le _ _).trans_lt (Nat.pow_lt_pow_left b.isLt (by decide))
  obtain ⟨gap,sq⟩ := digits (small i j) (small k l) equal
  obtain ⟨first,last⟩ := indices ij kl gap sq
  exact ⟨Fin.ext first,Fin.ext last⟩

end Erdos132.HorizontalRuler
#print axioms Erdos132.HorizontalRuler.strictMono
#print axioms Erdos132.HorizontalRuler.below_cube
#print axioms Erdos132.HorizontalRuler.gap_injective
