import PackedEvaluationCore
import PackedExpansion
import SparsePacked

namespace Erdos132.FiveColourPacking
open Erdos132.IntegerHitting

def encoded (w : Four) (ts : List Coefficient) : List Term :=
  ts.map fun t => (index w t.1,t.2)

theorem budget_encoded (w : Four) (ts : List Coefficient) :
    budget (encoded w ts) = (mass ts : Int) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change |t.2| + budget (encoded w ts) = ((t.2.natAbs + mass ts : Nat) : Int)
    simpa [ih]

theorem powers (b : Int) (w u : Four) :
    b^(index w u) = monomial (fun i => b^(slot w i)) u := by
  simp only [index,monomial,slot,pow_add,pow_mul]

theorem packed_encoded (b : Int) (w : Four) (ts : List Coefficient) :
    packed b (encoded w ts) = polynomial (monomial (fun i => b^slot w i)) ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change t.2*b^(index w t.1)+packed b (encoded w ts) = _
    simp only [powers,ih,polynomial,Int.cast_id]

theorem circuit_integer (x : Nat → Int) (f : Expr) : circuit x f = f.integer x := by
  induction f with
  | lit c => rfl
  | var i => rfl
  | add f g hf hg => simp only [circuit,Expr.integer,hf,hg]
  | sub f g hf hg => simp only [circuit,Expr.integer,hf,hg]
  | mul f g hf hg => simp only [circuit,Expr.integer,hf,hg]

private noncomputable def recover (d : Nat) (w : Four) (x : Nat → ℝ) (j : Nat) : ℝ := by
  classical
  exact if h : ∃ u ∈ exponents d,index w u=j then monomial x (Classical.choose h) else 0

theorem recover_eq {d : Nat} {w : Four} (good : injectiveTable (keys d w)=true)
    (x : Nat → ℝ) {u : Four} (mem : u∈exponents d) :
    recover d w x (index w u) = monomial x u := by
  classical
  have h : ∃ v ∈ exponents d,index w v=index w u := ⟨u,mem,rfl⟩
  rw [recover,dif_pos h]
  obtain ⟨belongs,equal⟩ := Classical.choose_spec h
  exact congrArg (monomial x) (encoded_injective good belongs mem equal)

theorem evaluate_encoded {d : Nat} {w : Four} (good : injectiveTable (keys d w)=true)
    (x : Nat → ℝ) (ts : List Coefficient) (bounded : ∀ t ∈ ts,t.1∈exponents d) :
    evaluate (recover d w x) (encoded w ts) = polynomial (monomial x) ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change (t.2 : ℝ)*recover d w x (index w t.1) + evaluate (recover d w x) (encoded w ts) =
      (t.2 : ℝ)*monomial x t.1 + polynomial (monomial x) ts
    rw [recover_eq good x (bounded t (.head _)),ih (fun u hu => bounded u (.tail _ hu))]

private theorem finite_limit (ts : List Term) :
    ∃ n : Nat, ∀ t ∈ ts,t.1<n := by
  induction ts with
  | nil => exact ⟨0,by simp⟩
  | cons t ts ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨max (t.1+1) m,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with eq|tail
    · subst u
      exact (Nat.lt_succ_self _).trans_le (Nat.le_max_left _ _)
    · exact (hm u tail).trans_le (Nat.le_max_right _ _)

/-- A single bounded radix evaluation proves that the circuit vanishes at
every real specialization of its four active variables. -/
theorem one_point_sound {d : Nat} {w : Four} (weights : injectiveTable (keys d w)=true)
    (f : Expr) (width : f.width≤4) (degree : f.degree≤d) (b : Int)
    (large : (f.majorant (fun _ => 1) : Int)<b)
    (checked : f.integer (fun i => b^(slot w i))=0)
    (x : Nat → ℝ) : circuit x f=0 := by
  let ts := expand f
  obtain ⟨N,hn⟩ := finite_limit (encoded w ts)
  have budget_lt : budget (encoded w ts)<b := by
    rw [budget_encoded]
    simpa [ts,mass_expand] using large
  have exact_value : packed b (encoded w ts)=0 := by
    rw [packed_encoded,circuit_expansion _ f width,circuit_integer]
    exact checked
  have bounded (t : Coefficient) (ht : t∈ts) : t.1∈exponents d := by
    have cap := (degree_bound f ht).trans degree
    rcases t with ⟨⟨a,b,c,e⟩,v⟩
    exact mem_exponents cap
  have zero := all_evaluations_zero b N (encoded w ts) hn budget_lt exact_value (recover d w x)
  rw [evaluate_encoded weights x ts bounded,circuit_expansion x f width] at zero
  exact zero


theorem trial_sound (f : Expr) (ok : trial f=true) (x : Nat → ℝ) : circuit x f=0 := by
  obtain ⟨bounds,hit⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨width,degree⟩ := of_decide_eq_true bounds
  have smaller : f.degree ≤ ceiling f.degree := by
    by_cases low : f.degree ≤ 3
    · simpa [ceiling,low] using low
    · by_cases mid : f.degree ≤ 4
      · simpa [ceiling,low,mid] using mid
      · simpa [ceiling,low,mid] using degree
  have injects : injectiveTable (keys (ceiling f.degree) (weights f.degree))=true := by
    by_cases low : f.degree ≤ 3
    · simpa [ceiling,weights,low] using cubic
    · by_cases mid : f.degree ≤ 4
      · simpa [ceiling,weights,low,mid] using quartic
      · simpa [ceiling,weights,low,mid] using quintic
  have b : (f.majorant (fun _ => 1) : Int) < radix f := by unfold radix; omega
  exact one_point_sound injects f width smaller (radix f) b
    (by simpa only [beq_iff_eq] using hit) x

end Erdos132.FiveColourPacking
#print axioms Erdos132.FiveColourPacking.one_point_sound
#print axioms Erdos132.FiveColourPacking.trial_sound
