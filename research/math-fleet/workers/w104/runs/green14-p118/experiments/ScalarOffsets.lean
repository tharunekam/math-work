import VariableShifts

namespace Green14Parallel

def offset (flag : Plane → Bool) : List Plane → Nat
  | [] => 0
  | p::ps => (if flag p then p.distance else 0) + offset flag ps

theorem rightScalar_apply (x : Nat → Bool) (k rows : Nat) (f : Bool)
    (bounded : ∀ i, rows≤i → x i=false) (q : Nat) :
    rightScalar x k rows f q = x (q + if f then k else 0) := by
  cases f <;> by_cases low : q<rows <;> simp [rightScalar,low]
  · exact (bounded q (by omega))
  · exact (bounded (q+k) (by omega))

theorem rightComposition (flag : Plane → Bool) (planes : List Plane) (x : Nat → Bool)
    (rows : Nat) (bounded : ∀ i, rows≤i → x i=false) (q : Nat) :
    scalar rightScalar rows flag planes x q = x (q+offset flag planes) := by
  induction planes generalizing x q with
  | nil => simp [offset,scalar]
  | cons p ps ih =>
    change scalar rightScalar rows flag ps (rightScalar x p.distance rows (flag p)) q = _
    have boundStep : ∀ i, rows≤i → rightScalar x p.distance rows (flag p) i=false := by
      intro i high
      simp [rightScalar, Nat.not_lt.mpr high]
    rw [ih _ boundStep, rightScalar_apply _ _ _ _ bounded, offset]
    congr 1
    omega

theorem leftComposition (flag : Plane → Bool) (planes : List Plane) (x : Nat → Bool)
    (rows q : Nat) (inside : q<rows) :
    scalar leftScalar rows flag planes x q =
       (if q<offset flag planes then false else x (q-offset flag planes)) := by
  induction planes generalizing x q with
  | nil => simp [scalar,offset]
  | cons p ps ih =>
    change scalar leftScalar rows flag ps (leftScalar x p.distance rows (flag p)) q = _
    rw [ih _ _ inside,offset]
    cases flag p with
    | false =>
      by_cases small : q<offset flag ps <;>
        simp [leftScalar,small,show q-offset flag ps<rows by omega]
    | true =>
      by_cases small : q<offset flag ps
      · have both : q<p.distance+offset flag ps := by omega
        simp [small,both]
      · by_cases shift : q-offset flag ps < p.distance
        · have both : q<p.distance+offset flag ps := by omega
          simp [leftScalar,small,both,shift,show q-offset flag ps<rows by omega]
        · have both : ¬q<p.distance+offset flag ps := by omega
          simp [leftScalar,small,both,shift,show q-offset flag ps<rows by omega]
          congr 1
          omega

#print axioms rightComposition
#print axioms leftComposition
end Green14Parallel
