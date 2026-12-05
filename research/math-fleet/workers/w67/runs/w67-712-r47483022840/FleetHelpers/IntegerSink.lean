import FleetHelpers.MultipartiteOrder
import Mathlib.Tactic.Linarith

noncomputable section
namespace FleetHelpers.IntegerSink
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

def degree (r : V→V→Prop) (i : V) : ℕ := by classical exact (univ.filter (r i)).card

def cost (d q : ℤ) : ℤ := (d-q)*(d-q+1)
def potential (t : ℤ) : ℤ := (max t 0)^3-max t 0

theorem cost_nonneg (d q : ℤ) : 0≤cost d q := by
  unfold cost
  by_cases h : q≤d
  · exact mul_nonneg (by omega) (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem step (h d q : ℤ) (upper : d-q≤ -h) :
    potential h - potential (h-1) ≤ 3*cost d q := by
  by_cases p : 0<h
  · simp only [potential,max_eq_left (by omega : 0≤h),max_eq_left (by omega : 0≤h-1),cost]
    nlinarith only [mul_nonneg (by omega : 0≤q-d-h) (by omega : 0≤q-d+h-1)]
  · simp only [potential,max_eq_right (by omega : h≤0),max_eq_right (by omega : h-1≤0)]
    linarith only [cost_nonneg d q]

theorem out_card (r : V→V→Prop) (i : V) (s : Finset V) (off : ∀ j∈s,¬r i j) :
    degree r i+s.card≤Fintype.card V := by
  classical
  have dis : Disjoint (univ.filter (r i)) s := disjoint_left.mpr (fun j hj h=>off j h (mem_filter.mp hj).2)
  have le := card_le_univ ((univ.filter (r i))∪s)
  rw [card_union_of_disjoint dis] at le
  exact le

theorem tail (r : V→V→Prop) (q : ℤ) (irr : ∀ i,¬r i i) (l : List V)
    (unique : l.Nodup) (order : SinkOrder.Reverse r l) :
    potential (q+l.length-Fintype.card V)-potential (q-Fintype.card V) ≤
      3*∑ i∈l.toFinset,cost (degree r i) q := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    have off : i∉l.toFinset := by simpa using fresh
    have no : ∀ j∈(i::l).toFinset,¬r i j := by
      intro j hj
      rcases List.mem_cons.mp (List.mem_toFinset.mp hj) with h|h
      · subst j; exact irr i
      · exact order.1 j h
    have le := out_card r i (i::l).toFinset no
    rw [List.toFinset_card_of_nodup unique] at le
    simp only [List.length_cons] at le
    have a := step (q+((l.length:ℤ)+1)-Fintype.card V) (degree r i) q (by omega)
    rw [show q+((l.length:ℤ)+1)-Fintype.card V-1=q+l.length-Fintype.card V by ring] at a
    have b := ih rest order.2
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,List.toFinset_cons,sum_insert off]
    linarith only [a,b]

theorem whole (r : V→V→Prop) (q : ℕ) (hn : q≤Fintype.card V) (irr : ∀ i,¬r i i)
    (l : List V) (unique : l.Nodup) (order : SinkOrder.Reverse r l) :
    potential ((q:ℤ)+l.length-Fintype.card V) ≤ 3*∑ i,cost (degree r i) q := by
  have h := tail r q irr l unique order
  have z : potential ((q:ℤ)-Fintype.card V)=0 := by
    simp [potential,max_eq_right (by omega : (q:ℤ)-Fintype.card V≤0)]
  rw [z,sub_zero] at h
  have extend := sum_le_sum_of_subset_of_nonneg (f:=fun i=>cost (degree r i) (q:ℤ))
    (subset_univ l.toFinset) (fun i _ _=>cost_nonneg _ _)
  linarith only [h,extend]

/-- The cubic sink charge dominates the exact two-block deficit at the
first admissible integer excess as well as at all larger ones. -/
theorem two_heavy (A B T E : ℤ) (a : 1≤A) (b : 1≤B) (t : T=A+B)
    (charge : potential T≤3*E) : A*B*T≤E := by
  have tpos : 2≤T := by omega
  simp only [potential,max_eq_left (by omega : 0≤T)] at charge
  have s := mul_nonneg (by omega : 0≤T) (sq_nonneg (A-B))
  have u := mul_nonneg (mul_nonneg (by omega : 0≤T) (by omega : 0≤T-2)) (by omega : 0≤T+2)
  subst T
  nlinarith only [charge,s,u]

#print axioms whole
#print axioms two_heavy
end FleetHelpers.IntegerSink
