import Closure
import TransferCertificate

namespace OeisA271648.Closure

open OeisA271648.Scanner
open OeisA271648.Transfer

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def letterTargets (i : Closure.State) : Multiset Closure.State :=
  (Finset.univ : Finset Letter).val.filterMap (transition i)

def arcTargets (i : Closure.State) : Multiset Closure.State :=
  (Finset.range (row i).size).val.bind fun j =>
    Multiset.replicate (arc i j).2 (endpoint (arc i j).1)

/-- The multiplicity of every destination in each row equals its number of
different letters, including all collisions of distinct letters. -/
theorem correct_weights : ∀ i : Closure.State, letterTargets i = arcTargets i := by
  decide +kernel

def readValue (v : Vec) (s : Option Closure.State) : ℤ := (s.map v).getD 0

private theorem sum_letters (i : Closure.State) (v : Vec) (m : Multiset Letter) :
    ((m.filterMap (transition i)).map v).sum =
      (m.map (fun e => readValue v (transition i e))).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons e m ih => cases h : transition i e <;> simp [h, ih, readValue]

private theorem sum_arcs (i : Closure.State) (v : Vec) (m : Multiset Nat) :
    ((m.bind fun j => Multiset.replicate (arc i j).2 (endpoint (arc i j).1)).map v).sum =
      (m.map (fun j => ((arc i j).2 : ℤ) * v (endpoint (arc i j).1))).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons j m ih => simp [ih, nsmul_eq_mul]

theorem pull_letters (i : Closure.State) (v : Vec) :
    pull v i = ∑ e : Letter, readValue v (transition i e) := by
  have h := congrArg (fun ms : Multiset Closure.State => (ms.map v).sum) (correct_weights i)
  change (((Finset.univ : Finset Letter).val.filterMap (transition i)).map v).sum =
    (((Finset.range (row i).size).val.bind fun j =>
      Multiset.replicate (arc i j).2 (endpoint (arc i j).1)).map v).sum at h
  rw [sum_letters, sum_arcs] at h
  exact h.symm

private def separateHead (n : Nat) : (Fin (n+1) → Letter) ≃ Letter × (Fin n → Letter) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv p := by
    rcases p with ⟨e,f⟩
    simp

noncomputable def total (n : Nat) (i : Closure.State) : ℤ := by
  classical
  exact ∑ f : Fin n → Letter, if accepts i (List.ofFn f) then 1 else 0

private theorem total_zero (i : Closure.State) : total 0 i = accepting i := by
  classical
  by_cases h : i.val = 10 ∨ i.val = 16 <;> simp [total, accepts, accepting, h]

theorem total_step (n : Nat) (i : Closure.State) :
    total (n+1) i = ∑ e : Letter, readValue (total n) (transition i e) := by
  classical
  let test (p : Letter × (Fin n → Letter)) : ℤ :=
    if accepts i (p.1 :: List.ofFn p.2) then 1 else 0
  unfold total
  rw [Fintype.sum_equiv (separateHead n) _ test (fun f => by
    simp [test, separateHead, List.ofFn_succ])]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  cases he : transition i e with
  | none => simp [test, accepts, he, readValue]
  | some j => simp [test, accepts, he, readValue]

theorem total_eq_walk (n : Nat) : total n = walk n accepting := by
  induction n with
  | zero => exact funext total_zero
  | succ n ih =>
    funext i
    rw [total_step, ← pull_letters, ih, show n+1 = 1+n by omega, walk_append]
    rfl

/-- Cardinality of distinct recognized words equals the exact matrix count. -/
theorem countWords_eq_walk (n : Nat) : (countWords n : ℤ) = walk n accepting 0 := by
  classical
  calc
    (countWords n : ℤ) =
        ∑ f : Fin n → Letter, if Recognized (List.ofFn f) then (1:ℤ) else 0 := by
          rw [← Finset.sum_filter]
          simp [countWords]
    _ = total n 0 := by simp only [total, recognizes_iff]
    _ = walk n accepting 0 := congrFun (total_eq_walk n) 0

end OeisA271648.Closure
