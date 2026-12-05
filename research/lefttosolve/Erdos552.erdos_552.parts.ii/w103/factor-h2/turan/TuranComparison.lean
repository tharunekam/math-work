import HostDegrees
import TruncatedOrders

/-! Compare every quadrilateral-free graph with a regular graph on the same order.
All edge counts are directed, so each ordinary edge contributes exactly two. -/
namespace Ramsey552.TuranComparison
open EdgePentagons RegularOrders HostDeletion

noncomputable def directed {n : Nat} (G : Graph (Fin n)) : Int := edges G id id

private theorem total_constant (n : Nat) (z : Int) :
    CutIncidence.total n (fun _=>z)=(n:Int)*z := by
  induction n with
  | zero => simp [CutIncidence.total]
  | succ n ih => simp [CutIncidence.total,ih,Int.add_mul]

private theorem total_congr (n : Nat) (f g : Nat→Int) (eq : ∀ i<n,f i=g i) :
    CutIncidence.total n f=CutIncidence.total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [CutIncidence.total];rw [ih (fun i hi=>eq i (by omega)),eq n (by omega)]

theorem regular_count {n k : Nat} (H : Graph (Fin n)) (regular : Degree H k) :
    directed H=(n:Int)*k := by
  unfold directed edges sumF
  rw [total_congr n _ (fun _ => (k:Int)) (by
    intro i hi;simp only [dif_pos hi,id_eq];exact HostDegrees.degree_fin H regular _),total_constant]

private theorem upper_identity (E n a : Int) :
    (E-n*a)*(E+n*a-n)+n*n*(a*(a-1)-n+1)=E*E-n*(E+n*(n-1)) := by grind

/-- A finite form of the Reiman bound. At order n the directed edge count is at
most n times the integer square root of n plus two inside the factor. -/
theorem upper {n : Nat} (G : Graph (Fin n)) : directed G≤(n:Int)*(n.sqrt+2) := by
  let E := directed G
  let s : Int := n.sqrt
  have npos : 0≤(n:Int) := by omega
  have spos : 0≤s := by dsimp [s];omega
  have sqrtBound : (n:Int)<(s+1)*(s+1) := by
    dsimp only [s]
    have bound : n<(n.sqrt+1)*(n.sqrt+1) := Nat.lt_succ_sqrt n
    exact_mod_cast bound
  have edge : E*E≤(n:Int)*(E+(n:Int)*(n-1)) := inside G id (fun _ _ e=>e)
  change E≤(n:Int)*(s+2)
  by_cases done : E≤(n:Int)*(s+2)
  · exact done
  · have ns := Int.mul_nonneg npos spos
    have mul : (n:Int)*(s+2)=(n:Int)*s+(n:Int)*2 := Int.mul_add _ _ _
    have one := Int.mul_pos (show 0<E-(n:Int)*(s+2) by omega)
      (show 0<E+(n:Int)*(s+2)-n by omega)
    have shift : (s+2)*(s+1)=(s+1)*(s+1)+(s+1) := by grind
    have two := Int.mul_nonneg (Int.mul_nonneg npos npos)
      (show 0≤(s+2)*(s+1)-(n:Int)+1 by omega)
    have identity := upper_identity E n (s+2)
    rw [show s+2-1=s+1 by omega] at identity
    omega

private theorem remove_rounding {d s k : Nat} (large : 10*d+6≤s)
    (ratio : (2*d+1)*s≤(2*d+2)*(k+3)) : d*(s+2)≤(d+1)*k := by
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_assoc] at ratio ⊢
  omega

/-- One graph H attains the stated multiplicative comparison against every G of that order. -/
theorem finite_comparison {d k n : Nat} (H : Graph (Fin n)) (regular : Degree H k)
    (large : 10*d+6≤n.sqrt) (ratio : (2*d+1)*n.sqrt≤(2*d+2)*(k+3))
    (G : Graph (Fin n)) : (d:Int)*directed G≤(d+1)*directed H := by
  have lower := remove_rounding large ratio
  have num : (d:Int)*(n.sqrt+2)≤(d+1)*(k:Int) := by exact_mod_cast lower
  have scale := Int.mul_le_mul_of_nonneg_left num (show 0≤(n:Int) by omega)
  have cap := Int.mul_le_mul_of_nonneg_left (upper G) (show 0≤(d:Int) by omega)
  rw [regular_count H regular]
  calc
    _ ≤ (d:Int)*((n:Int)*(n.sqrt+2)) := cap
    _ = (n:Int)*((d:Int)*(n.sqrt+2)) := Int.mul_left_comm _ _ _
    _ ≤ (n:Int)*((d+1)*(k:Int)) := scale
    _ = _ := Int.mul_left_comm _ _ _

/-- The number-theoretic hypothesis says that arbitrarily short relative intervals
contain primes at every sufficiently large point. It is a standard consequence of PNT. -/
def RelativePrimes : Prop := ∀ d : Nat, 0<d → ∃ B, ∀ s, B≤s →
  ∃ p, TruncatedOrders.Prime p ∧ s<p ∧ d*p≤(d+1)*s

theorem all_large (primes : RelativePrimes) (d : Nat) :
    ∃ N, ∀ n≥N, ∃ k, ∃ H : Graph (Fin n), k%2=0 ∧ Degree H k ∧
      ∀ G : Graph (Fin n), (d:Int)*directed G≤(d+1)*directed H := by
  obtain ⟨B,density⟩ := TruncatedOrders.asymptotic_degree primes (2*d+1) (by omega)
  let T := B+10*d+6
  refine ⟨T*T,?_⟩
  intro n size
  have room : T≤n.sqrt := by
    by_cases yes : T≤n.sqrt
    · exact yes
    · have bound := Nat.mul_self_le_mul_self (show n.sqrt+1≤T by omega)
      have small : n<(n.sqrt+1)*(n.sqrt+1) := Nat.lt_succ_sqrt n
      omega
  obtain ⟨k,even,⟨H,regular⟩,ratio⟩ := density n (by dsimp [T] at room;omega)
  exact ⟨k,H,even,regular,finite_comparison H regular (by dsimp [T] at room;omega) ratio⟩

#print axioms regular_count
#print axioms upper
#print axioms finite_comparison
#print axioms all_large
end Ramsey552.TuranComparison
