module
public import Init

@[expose] public section

namespace TwoVectorEnergy

abbrev Vector := Int × Int

def dot (a b : Vector) : Int := a.1*b.1 + a.2*b.2

def xsum (vs : List Vector) : Int := (vs.map Prod.fst).sum
def ysum (vs : List Vector) : Int := (vs.map Prod.snd).sum

theorem rowSum (a : Vector) (vs : List Vector) :
    (vs.map (dot a)).sum = a.1*xsum vs + a.2*ysum vs := by
  induction vs with
  | nil => simp [xsum, ysum]
  | cons b vs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    simp only [xsum, ysum, dot, List.map_cons, List.sum_cons]
    grind

/-- The sum runs over all ordered pairs, including the diagonal. -/
theorem allPairs (vs : List Vector) :
    (vs.map (fun a => (vs.map (dot a)).sum)).sum =
      xsum vs * xsum vs + ysum vs * ysum vs := by
  simp only [rowSum]
  have fixed (xs : List Vector) (p q : Int) :
      (xs.map (fun a => a.1*p + a.2*q)).sum = xsum xs*p + ysum xs*q := by
    induction xs with
    | nil => simp [xsum, ysum]
    | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      simp only [xsum, ysum, List.map_cons, List.sum_cons]
      grind
  exact fixed vs (xsum vs) (ysum vs)

theorem allPairs_nonneg (vs : List Vector) :
    0 ≤ (vs.map (fun a => (vs.map (dot a)).sum)).sum := by
  rw [allPairs]
  have square_nonneg (a : Int) : 0 ≤ a*a := by
    by_cases h : 0 ≤ a
    · exact Int.mul_nonneg h h
    · have h' : 0 ≤ -a := by omega
      have hn := Int.mul_nonneg h' h'
      grind
  have hx := square_nonneg (xsum vs)
  have hy := square_nonneg (ysum vs)
  omega

#print axioms allPairs
#print axioms allPairs_nonneg

end TwoVectorEnergy
