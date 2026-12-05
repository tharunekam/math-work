prelude
import BinaryAntipodal
import BinaryScaleBarrier

namespace Erdos77Antipodal

open Erdos77Binary
open Erdos77BinaryScale

private theorem mass_le_indicator (m : Nat) (P Q : Cube m → Prop) [∀ x, Decidable (Q x)]
    (h : ∀ x, P x → Q x) : mass m P ≤ total m (fun x => if Q x then 1 else 0) := by
  apply total_mono
  intro x
  change (@ite Int (P x) (Classical.propDecidable _) 1 0) ≤ _
  by_cases hp : P x
  · rw [if_pos hp,if_pos (h x hp)]
    decide
  · rw [if_neg hp]
    split <;> decide

private theorem zero_total (m : Nat) : total m (fun _ => 0)=0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [total,ih,Int.add_zero]

private theorem empty_mass (m : Nat) (P : Cube m → Prop) (h : ∀x, ¬P x) : mass m P=0 := by
  change total m (fun x => @ite Int (P x) (Classical.propDecidable _) 1 0)=0
  have pt (x : Cube m) : (@ite Int (P x) (Classical.propDecidable _) 1 0)=0 := if_neg (h x)
  rw [funext pt,zero_total]

theorem graph_degree (n : Nat) (u : Cube (n+1)) (a : Bool) :
    2*mass (n+1) (Edge n a u) ≤ (2:Int)^(n+1) := by
  have h := mass_le_indicator (n+1) (Edge n a u) (fun x => a=shade n u x)
    (fun _ hx => hx.2.2.2.symm)
  have e := raw_degree n u a
  unfold ind at e
  omega

theorem graph_pair (n : Nat) (u v : Cube (n+1)) (ne : u≠v) (a : Bool) :
    4*mass (n+1) (fun x => Edge n a u x ∧ Edge n a v x) ≤ (2:Int)^(n+1) := by
  by_cases same : u.2=v.2
  · rw [empty_mass (n+1) _ (fun x h => partners_incompatible ne same x (h.1.2.2.2.trans h.2.2.2.2.symm))]
    exact Int.pow_nonneg (by decide)
  · have h := mass_le_indicator (n+1) (fun x => Edge n a u x ∧ Edge n a v x)
        (fun x => a=shade n u x ∧ a=shade n v x) (fun _ hx => ⟨hx.1.2.2.2.symm,hx.2.2.2.2.symm⟩)
    have e := raw_pair n u v same a a
    unfold both at e
    omega

theorem graph_triple (n : Nat) (u v w : Cube (n+1)) (huv : u≠v) (huw : u≠w) (hvw : v≠w) (a : Bool) :
    8*mass (n+1) (fun x => Edge n a u x ∧ Edge n a v x ∧ Edge n a w x) ≤ (2:Int)^(n+1) := by
  have pos : 0 ≤ (2:Int)^(n+1) := Int.le_of_lt (Int.pow_pos (by decide))
  by_cases uv : u.2=v.2
  · rw [empty_mass (n+1) _ (fun x h => partners_incompatible huv uv x (h.1.2.2.2.trans h.2.1.2.2.2.symm))]
    exact pos
  by_cases uw : u.2=w.2
  · rw [empty_mass (n+1) _ (fun x h => partners_incompatible huw uw x (h.1.2.2.2.trans h.2.2.2.2.2.symm))]
    exact pos
  by_cases vw : v.2=w.2
  · rw [empty_mass (n+1) _ (fun x h => partners_incompatible hvw vw x (h.2.1.2.2.2.trans h.2.2.2.2.2.symm))]
    exact pos
  have h := mass_le_indicator (n+1) (fun x => Edge n a u x ∧ Edge n a v x ∧ Edge n a w x)
    (fun x => a=shade n u x ∧ a=shade n v x ∧ a=shade n w x)
    (fun _ hx => ⟨hx.1.2.2.2.symm,hx.2.1.2.2.2.symm,hx.2.2.2.2.2.symm⟩)
  have e := raw_triple n u v w uv uw vw a a a
  unfold tri at e
  omega

theorem three_capacity_margin (k : Nat) (hk : 6≤k) : size k+8≤8*cap (k-3) k := by
  have a := (size_step (k-1)).2
  have b := (size_step (k-2)).2
  have c := (size_step (k-3)).2
  rw [show k-1+1=k by omega] at a
  rw [show k-2+1=k-1 by omega] at b
  rw [show k-3+1=k-2 by omega] at c
  have d:=index_le_size k
  unfold cap
  rw [Nat.min_eq_left (show k-3≤k by omega), Nat.max_eq_right (show k-3≤k by omega)]
  change size k+8≤8*(if k-3≤1 then k-3 else max k (min (size (k-3)+(if 3≤k-3 then 2 else 0)) (size k)))
  rw [if_neg (show ¬k-3≤1 by omega),if_pos (show 3≤k-3 by omega)]
  omega

/-- At every scale, this genuine two-coloring realizes the candidate diagonal order
minus one and all three monochromatic predecessor bounds. -/
theorem actual_three_predecessors (k : Nat) (hk : 6≤k) :
    ∃ n, n+1=exponent k ∧ mass (n+1) (fun u => u≠origin _)=(cap k k:Int)-1 ∧
    (∀u a, mass (n+1) (Edge n a u)≤(cap (k-1) k:Int)-1) ∧
    (∀(u v : Cube (n+1)), u≠v → ∀a, mass (n+1) (fun x => Edge n a u x ∧ Edge n a v x)≤(cap (k-2) k:Int)-1) ∧
    (∀(u v w : Cube (n+1)), u≠v → u≠w → v≠w → ∀a,
      mass (n+1) (fun x => Edge n a u x ∧ Edge n a v x ∧ Edge n a w x)≤(cap (k-3) k:Int)-1) := by
  let n:=exponent k-1
  have ex := (exponent_bounds k).1
  have dim : n+1=exponent k := by dsimp [n]; omega
  have card : (2:Int)^(n+1)=(size k:Int) := by rw [dim]; rfl
  have margin := diagonal_capacity_margins k (by omega)
  have third := three_capacity_margin k hk
  refine ⟨n,dim,?_,?_,?_,?_⟩
  · rw [vertices,card,cap_diagonal (by omega)]
  · intro u a
    have h:=graph_degree n u a
    rw [card] at h
    omega
  · intro u v ne a
    have h:=graph_pair n u v ne a
    rw [card] at h
    omega
  · intro u v w uv uw vw a
    have h:=graph_triple n u v w uv uw vw a
    rw [card] at h
    omega

end Erdos77Antipodal

#print axioms Erdos77Antipodal.graph_degree
#print axioms Erdos77Antipodal.graph_pair
#print axioms Erdos77Antipodal.graph_triple
#print axioms Erdos77Antipodal.three_capacity_margin
#print axioms Erdos77Antipodal.actual_three_predecessors
