prelude
import RamseyWeightedTrace
import RamseyPascalCore
import Init.Data.AC

namespace Erdos77WeightedTraces

open Erdos77Binary (Cube)
open Erdos77Pascal (Triangle)

theorem face_add (n : Nat) (F H : Cube n → Nat) (T : Cube n) :
    facePopulation n (fun x => F x+H x) T =
      facePopulation n F T + facePopulation n H T := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases T with ⟨b,t⟩
    cases b with
    | false => exact ih _ _ t
    | true =>
      simp only [facePopulation]
      rw [←ih]
      apply congrArg (fun f => facePopulation n f t)
      funext x
      omega

theorem face_mono (n : Nat) {F H : Cube n → Nat} (h : ∀ x, F x ≤ H x) (T : Cube n) :
    facePopulation n F T ≤ facePopulation n H T := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    rcases T with ⟨b,t⟩
    cases b with
    | false => exact ih (fun x => h (false,x)) t
    | true => exact ih (fun x => Nat.add_le_add (h (false,x)) (h (true,x))) t

/-- The subset zeta transform of the actual multiplicities C(k,j+|U|).
This is Vandermonde's identity on every face simultaneously. -/
theorem binomial_faces (B : Triangle) (m k j : Nat) (T : Cube m) :
    facePopulation m (fun U => B.entry k (j+ones m U)) T =
      B.entry (k+ones m T) (j+ones m T) := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    rcases T with ⟨b,t⟩
    cases b with
    | false => exact ih j t
    | true =>
      simp only [facePopulation,ones]
      rw [face_add,ih]
      have offset : (fun U : Cube m => B.entry k (j+(ones m U+1))) =
          (fun U : Cube m => B.entry k ((j+1)+ones m U)) := by
        funext U
        rw [show j+(ones m U+1)=(j+1)+ones m U by omega]
      rw [offset, ih]
      rw [show k+(ones m t+1)=k+ones m t+1 by omega,
        show j+(ones m t+1)=j+ones m t+1 by omega,
        show j+1+ones m t=j+ones m t+1 by omega, B.next]

def emptyTrace (m : Nat) (x : Cube m) : Nat := if ones m x=0 then 1 else 0

theorem empty_face (m : Nat) (T : Cube m) : facePopulation m (emptyTrace m) T=1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rcases T with ⟨b,t⟩
    cases b with
    | false => exact ih t
    | true =>
      change facePopulation m (fun U => emptyTrace m U +
        (if ones m U+1=0 then 1 else 0)) t=1
      simpa only [Nat.succ_ne_zero,if_false,Nat.add_zero] using ih t

/-- There are C(k,|U|) copies of every nonempty trace and no empty trace. -/
def saturatedTrace (B : Triangle) (k m : Nat) (U : Cube m) : Nat :=
  if ones m U=0 then 0 else B.entry k (ones m U)

theorem saturated_face (B : Triangle) (k m : Nat) (T : Cube m) :
    1+facePopulation m (saturatedTrace B k m) T=B.entry (k+ones m T) (ones m T) := by
  have split : (fun U => emptyTrace m U + saturatedTrace B k m U) =
      (fun U => B.entry k (0+ones m U)) := by
    funext U
    by_cases h : ones m U=0
    · simp only [emptyTrace,saturatedTrace,h,if_true,Nat.add_zero,B.zero]
    · simp only [emptyTrace,saturatedTrace,h,if_false,Nat.zero_add]
  have full := binomial_faces B m k 0 T
  rw [←split, face_add, empty_face, Nat.zero_add] at full
  exact full

/-- Uniform multiplicity c at one positive width s satisfies all
binomial face caps as soon as c≤C(k,s). -/
theorem single_width_faces (B : Triangle) (k m s c : Nat) (pos : 0<s)
    (hc : c≤B.entry k s) (T : Cube m) :
    1+facePopulation m (fun U => if ones m U=s then c else 0) T ≤
      B.entry (k+ones m T) (ones m T) := by
  rw [←saturated_face B k m T]
  apply Nat.add_le_add_left
  apply face_mono
  intro U
  by_cases eq : ones m U=s
  · have nz : s≠0 := by omega
    simpa only [saturatedTrace,eq,if_true,nz,if_false] using hc
  · simp only [eq,if_false,Nat.zero_le]

private theorem add_congr {a b c d : Nat} (h : a=c) (j : b=d) : a+b=c+d := by
  cases h
  cases j
  rfl

/-- A marked coordinate of a uniform positive width slice contains
precisely the masks with one less chosen coordinate on the remaining cube. -/
theorem width_total (B : Triangle) (above : ∀ t, B.entry 0 (t+1)=0) (m s c : Nat) :
    weigh 1 1 m (fun U => if ones m U=s then c else 0) = c*B.entry m s := by
  induction m generalizing s with
  | zero =>
    cases s with
    | zero => simp only [weigh,ones,if_true,B.zero,Nat.mul_one]
    | succ s => simp only [weigh,ones,Nat.zero_ne_add_one,if_false,above,Nat.mul_zero]
  | succ m ih =>
    cases s with
    | zero =>
      simp only [weigh,ones,Nat.succ_ne_zero,if_false,Nat.one_mul,B.zero,Nat.mul_one]
      have z := ih 0
      rw [B.zero,Nat.mul_one] at z
      have zeroSum := weigh_scale m 1 1 0 (fun _ => 0)
      simp only [Nat.zero_mul] at zeroSum
      rw [zeroSum,Nat.add_zero]
      calc
        _ = weigh 1 1 m (fun U => if ones m U=0 then c else 0) := by
          apply congrArg (weigh 1 1 m)
          funext U
          by_cases h : ones m U=0 <;> simp [h]
        _ = c := z
    | succ s =>
      simp only [weigh,ones,Nat.add_right_cancel_iff,Nat.one_mul,B.next,Nat.mul_add]
      have a := ih (s+1)
      have b := ih s
      calc
        _ = (weigh 1 1 m (fun U => if ones m U=s+1 then c else 0)) +
            weigh 1 1 m (fun U => if ones m U=s then c else 0) := by
          apply add_congr <;> apply congrArg (weigh 1 1 m) <;> funext U
          · by_cases h : ones m U=s+1 <;> simp [h]
          · by_cases h : ones m U=s <;> simp [h]
        _ = _ := by rw [a,b,Nat.add_comm]

theorem marked_width_total (B : Triangle) (above : ∀ t, B.entry 0 (t+1)=0) (m s c : Nat) :
    weigh 1 1 m (fun U => if ones (m+1) (true,U)=s+1 then c else 0) = c*B.entry m s := by
  simpa only [ones,Nat.add_right_cancel_iff] using width_total B above m s c

end Erdos77WeightedTraces

#print axioms Erdos77WeightedTraces.face_add
#print axioms Erdos77WeightedTraces.face_mono
#print axioms Erdos77WeightedTraces.binomial_faces
#print axioms Erdos77WeightedTraces.empty_face
#print axioms Erdos77WeightedTraces.saturated_face
#print axioms Erdos77WeightedTraces.single_width_faces
#print axioms Erdos77WeightedTraces.width_total
#print axioms Erdos77WeightedTraces.marked_width_total
