import Std

namespace MO460505.UniformSignedRank

/-- A plane has `l` designated and `b` other marks inside the flat. -/
structure Slice where
  l : Nat
  b : Nat
  inside : Bool

def Slice.sizeBound (s : Slice) : Prop :=
  s.l+s.b ≤ if s.inside then 4 else 2

def Slice.indicator (s : Slice) : Nat := if s.inside then 1 else 0

theorem insidePlane {l b : Nat} (size : l+b ≤ 4) : l*b ≤ l+2 := by
  have c : l=0 ∨ l=1 ∨ l=2 ∨ l=3 ∨ l=4 := by omega
  rcases c with c | c | c | c | c <;> subst l <;> simp_all <;> omega

theorem outsidePlane {l b : Nat} (size : l+b ≤ 2) : l*b ≤ l := by
  have c : l=0 ∨ l=1 ∨ l=2 := by omega
  rcases c with c | c | c <;> subst l <;> simp_all <;> omega

theorem localBound (s : Slice) (h : s.sizeBound) :
    s.l*s.b ≤ s.l + 2*s.indicator := by
  rcases s with ⟨l,b,i⟩
  cases i with
  | false =>
    change l+b ≤ 2 at h
    change l*b ≤ l+2*0
    simpa using outsidePlane h
  | true =>
    change l+b ≤ 4 at h
    change l*b ≤ l+2*1
    simpa using insidePlane h

def cross : List Slice → Nat
  | [] => 0
  | a::xs => a.l*a.b + cross xs

def chosenIncidences : List Slice → Nat
  | [] => 0
  | a::xs => a.l + chosenIncidences xs

def contained : List Slice → Nat
  | [] => 0
  | a::xs => a.indicator + contained xs

theorem flatBound (xs : List Slice) (h : ∀ x ∈ xs, x.sizeBound) :
    cross xs ≤ chosenIncidences xs + 2*contained xs := by
  induction xs with
  | nil => simp [cross,chosenIncidences,contained]
  | cons a xs ih =>
    have each := localBound a (h a (by simp))
    have rest := ih (fun x hx => h x (by simp [hx]))
    simp only [cross,chosenIncidences,contained]
    omega

theorem maximumNeighbours {light nonlight : Nat}
    (degree : light+nonlight=36) (number : nonlight≤25) : 11≤light := by omega

theorem heavyNeighbours {light nonlight : Nat}
    (degree : light+nonlight=27) (number : nonlight≤25) : 2≤light := by omega

theorem signedRankSevenObstruction {t q e : Nat} (xs : List Slice)
    (sections : ∀ x ∈ xs, x.sizeBound)
    (lightIncidences : chosenIncidences xs = 39)
    (joinedPairs : 55+2*t ≤ cross xs) (pivot : e ≤ 1)
    (weight : 33+3*t+12*e = 3*(contained xs+q+8)) : False := by
  have cut := flatBound xs sections
  omega

end MO460505.UniformSignedRank

#print axioms MO460505.UniformSignedRank.insidePlane
#print axioms MO460505.UniformSignedRank.outsidePlane
#print axioms MO460505.UniformSignedRank.localBound
#print axioms MO460505.UniformSignedRank.flatBound
#print axioms MO460505.UniformSignedRank.maximumNeighbours
#print axioms MO460505.UniformSignedRank.heavyNeighbours
#print axioms MO460505.UniformSignedRank.signedRankSevenObstruction
