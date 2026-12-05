import InvariantLinePolicies
import InvariantPlateauInteger
import OriginalPolicyCounts

open scoped BigOperators
namespace VegaInvariantLineBinding
open VegaPlateauInteger VegaInvariantLinePolicies W113Vega13
open VegaC00Primitive (bit rowMask)

noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 0

private def av (u : Aff) (t : ℝ) : ℝ := (u.c:ℝ)+(u.s:ℝ)*t
private def pv (q : Poly) (t : ℝ) : ℝ := (q.a:ℝ)+(q.b:ℝ)*t+(q.c:ℝ)*t^2

private theorem fin_intSum (n : Nat) (f : Nat → Int) : (∑ i : Fin n, f i.val)=intSum n f := by
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin n, f i.val)+f n=intSum n f+f n
    rw [ih]

private theorem cast13 (f : Nat → Int) : (intSum 13 f : ℝ)=∑ i : Index,(f i.val:ℝ) := by
  rw [←fin_intSum]
  push_cast

private theorem truncate (f : Nat → Int) (k n : Nat) (h : k≤n) :
    intSum n (fun i => if i<k then f i else 0)=intSum k f := by
  induction n with
  | zero =>
    have hk : k=0 := by omega
    subst k
    rfl
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with l | e
    · have hn : k≤n := by omega
      change intSum n (fun i => if i<k then f i else 0)+(if n<k then f n else 0)=_
      rw [if_neg (by omega : ¬ n<k),add_zero,ih hn]
    · subst k
      rw [←fin_intSum,←fin_intSum]
      exact Finset.sum_congr rfl (fun i _ => if_pos i.isLt)

private theorem original_bit (i j : Index) : bit (rowMask i.val) j.val=true ↔ FlatVega.graph i j := by
  exact (show ∀ i j : Index, bit (rowMask i.val) j.val=true ↔ FlatVega.graph i j by decide +kernel) i j

private def upper (f : Index → Index → ℝ) : ℝ :=
  ∑ j : Index, ∑ i : Index, if i<j ∧ FlatVega.graph i j then f i j else 0

private theorem edge_int (f : Nat → Nat → Int) : edgeSum f =
    ∑ j : Index,∑ i : Index, if i<j ∧ FlatVega.graph i j then f i.val j.val else 0 := by
  unfold edgeSum
  rw [←fin_intSum]
  apply Finset.sum_congr rfl
  intro j _
  let g (i : Nat) := if bit (rowMask i) j.val then f i j.val else 0
  calc
    intSum j.val g = intSum 13 (fun i => if i<j.val then g i else 0) :=
      (truncate g j.val 13 j.isLt.le).symm
    _ = ∑ i : Index, if i.val<j.val then g i.val else 0 := (fin_intSum _ _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i<j
      · have hv : i.val<j.val := h
        cases b : bit (rowMask i.val) j.val with
        | false =>
          have no : ¬FlatVega.graph i j := by
            intro edge
            have yes := (original_bit i j).2 edge
            simp [b] at yes
          simp [g,h,hv,b,no]
        | true => simp [g,h,hv,b,(original_bit i j).1 b]
      · have hv : ¬i.val<j.val := h
        simp [h,hv]

private theorem edge_real (f : Nat → Nat → Int) :
    (edgeSum f : ℝ)=upper (fun i j => (f i.val j.val:ℝ)) := by
  rw [edge_int]
  unfold upper
  simp only [Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i<j ∧ FlatVega.graph i j <;> simp [h]

private theorem combine (a b c : Index → Index → ℝ) (t : ℝ) :
    upper a+upper b*t+upper c*t^2 =
      upper (fun i j => a i j+b i j*t+c i j*t^2) := by
  unfold upper
  simp only [Finset.sum_mul,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i<j ∧ FlatVega.graph i j <;> simp [h]

private theorem upper_product (x : Index → ℝ) :
    upper (fun i j => x i*x j)=VegaTransport.form FlatVega.graph x x/2 := by
  calc
    upper (fun i j => x i*x j) =
        ∑ i : Index,∑ j : Index, if i<j ∧ FlatVega.graph i j then x i*x j else 0 := Finset.sum_comm
    _ = VegaRayPolicies.GraphCounts.upperReal x x := by
      unfold VegaRayPolicies.GraphCounts.upperReal
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i<j ∧ FlatVega.graph i j <;> simp [VegaRayPolicies.GraphCounts.tag,h]
    _ = _ := by rw [VegaRayPolicies.GraphCounts.form_is_twice_upper]; ring

private theorem capacity_value (t : ℝ) (i : Index) : av (capacity i.val) t=cap40 t i := by
  fin_cases i <;> norm_num [av,capacity,cap40] <;> ring

private theorem full_value (t : ℝ) (m : Mask) (i : Index) :
    av (full m.val i.val) t = if bit m.val i.val=true then cap40 t i else 0 := by
  cases b : bit m.val i.val <;> simp [full,b,av,←capacity_value t i]

private theorem residual_value (t : ℝ) (m : Mask) : av (residual m.val) t=residual40 t m := by
  have fullSum : (∑ i : Index,av (full m.val i.val) t)=
      ∑ i : Index, if bit m.val i.val=true then cap40 t i else 0 :=
    Finset.sum_congr rfl (fun i _ => full_value t m i)
  unfold av at fullSum
  simp only [Finset.sum_add_distrib,←Finset.sum_mul] at fullSum
  rw [residual40_sum]
  simp only [av,residual,Int.cast_sub,Int.cast_ofNat,Int.cast_neg,cast13]
  linarith only [fullSum]

private theorem selected_value (t : ℝ) (p : Index) (m : Mask) (i : Index) :
    av (selected p.val m.val i.val) t=rawPolicy t p m i := by
  rw [rawPolicy_apply]
  by_cases h : i=p
  · subst i; simp only [selected,if_pos rfl,residual_value]
  · have n : i.val≠p.val := fun e => h (Fin.ext e)
    simp only [selected,if_neg h,if_neg n,full_value]

private theorem gap_value (t : ℝ) (p : Index) (m : Mask) :
    pv (row p.val m.val).gap t=rawCost t p m-30 := by
  let z (i : Index) := selected p.val m.val i.val
  let A (i j : Index) : ℝ := ((z i).c:ℝ)*((z j).c:ℝ)
  let B (i j : Index) : ℝ := ((z i).c:ℝ)*((z j).s:ℝ)+((z j).c:ℝ)*((z i).s:ℝ)
  let C (i j : Index) : ℝ := ((z i).s:ℝ)*((z j).s:ℝ)
  calc
    _ = (upper A+upper B*t+upper C*t^2)-30 := by
      simp only [pv,row,Int.cast_sub,Int.cast_ofNat,edge_real,Int.cast_mul,Int.cast_add]
      change (upper A-30)+upper B*t+upper C*t^2=_
      ring
    _ = upper (fun i j => A i j+B i j*t+C i j*t^2)-30 :=
      congrArg (fun v : ℝ => v-30) (combine A B C t)
    _ = upper (fun i j => rawPolicy t p m i*rawPolicy t p m j)-30 := by
      apply congrArg (fun v : ℝ => v-30)
      apply congrArg upper
      funext i j
      calc
        _=av (z i) t*av (z j) t := by dsimp [A,B,C,av]; ring
        _=_ := by simp only [z,selected_value]
    _ = _ := by rw [upper_product] <;> rfl

/-- All three tested row values coincide with the residual, pivot slack
and original unordered edge-cost gap in units of 1/1600. -/
theorem original_coefficients (t : ℝ) (p : Index) (m : Mask) :
    let r := row p.val m.val
    ((r.residual.c:ℝ)+(r.residual.s:ℝ)*t=residual40 t m) ∧
    ((r.slack.c:ℝ)+(r.slack.s:ℝ)*t=cap40 t p-residual40 t m) ∧
    ((r.gap.a:ℝ)+(r.gap.b:ℝ)*t+(r.gap.c:ℝ)*t^2=rawCost t p m-30) := by
  refine ⟨residual_value t m,?_,gap_value t p m⟩
  change (((capacity p.val).c-(residual m.val).c:Int):ℝ)+
    (((capacity p.val).s-(residual m.val).s:Int):ℝ)*t=_
  rw [←capacity_value,←residual_value]
  simp only [Int.cast_sub,av]
  ring

end
end VegaInvariantLineBinding

#print axioms VegaInvariantLineBinding.original_coefficients
