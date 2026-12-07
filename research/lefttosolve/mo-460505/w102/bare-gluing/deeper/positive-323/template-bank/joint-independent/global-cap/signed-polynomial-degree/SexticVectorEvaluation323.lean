import QuinticPolynomials323

namespace W102.Sextic323.Interpolant
open W102.TernarySignedDegree W102.BareCubic323 W102.Sextic323.QuinticPolynomials

structure VectorMonomial where
  coefficient : Point
  verticalExponent : Nat
  horizontalIndices : List H
  bound : verticalExponent+horizontalIndices.length≤6

def scale (v : Point) (a : T) : Point := fun i => v i*a

private theorem zeroScale (v : Point) : scale v 0=origin := by
  funext i
  change v i*0=0
  grind

private theorem oneScale (v : Point) : scale v 1=v := by
  funext i
  change v i*1=v i
  grind

private theorem twoScale (v : Point) : scale v 2=plus v v := by
  funext i
  change v i*2=v i+v i
  grind

theorem linear_scale (L : Point → T) (lin : Additive L) (v : Point) (s : T) :
    L (scale v s)=L v*s := by
  rcases trits s with rfl | rfl | rfl
  · rw [zeroScale,lin.zeroEq]; grind
  · rw [oneScale]; grind
  · rw [twoScale,lin.plusEq]; grind

def vectorHorizontal (v : Point) : List H → V H → Point
  | [], _ => v
  | i::is, x => vectorHorizontal (scale v (x i)) is x

private theorem linear_horizontal (L : Point → T) (lin : Additive L)
    (v : Point) (indices : List H) (x : V H) :
    L (vectorHorizontal v indices x)=horizontal (L v) indices x := by
  induction indices generalizing v with
  | nil => rfl
  | cons i is ih =>
    change L (vectorHorizontal (scale v (x i)) is x)=horizontal (L v*x i) is x
    rw [ih,linear_scale L lin]

def term (m : VectorMonomial) (u : T) (x : V H) : Point :=
  scale (vectorHorizontal m.coefficient m.horizontalIndices x) (power u m.verticalExponent)

def asScalar (L : Point → T) (m : VectorMonomial) : Monomial H :=
  ⟨L m.coefficient,m.verticalExponent,m.horizontalIndices⟩

theorem scalar_degree (L : Point → T) (terms : List VectorMonomial)
    (m : Monomial H) (hm : m ∈ terms.map (asScalar L)) :
    m.verticalExponent+m.horizontalIndices.length≤6 := by
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hm
  exact v.bound

private theorem linear_term (L : Point → T) (lin : Additive L) (m : VectorMonomial)
    (u : T) (x : V H) :
    L (term m u x)=evalMonomial (asScalar L m) u x := by
  change L (scale (vectorHorizontal m.coefficient m.horizontalIndices x) (power u m.verticalExponent))=
    power u m.verticalExponent*horizontal (L m.coefficient) m.horizontalIndices x
  rw [linear_scale L lin,linear_horizontal L lin]
  grind

def evaluate : List VectorMonomial → T → V H → Point
  | [], _, _ => origin
  | m::ms,u,x => plus (term m u x) (evaluate ms u x)

theorem linear_evaluate (L : Point → T) (lin : Additive L) (ms : List VectorMonomial) (u : T) (x : V H) :
    L (evaluate ms u x)=evalPolynomial (ms.map (asScalar L)) u x := by
  induction ms with
  | nil => exact lin.zeroEq
  | cons m ms ih =>
    change L (plus (term m u x) (evaluate ms u x))=
      evalMonomial (asScalar L m) u x+evalPolynomial (ms.map (asScalar L)) u x
    rw [lin.plusEq,linear_term L lin,ih]

structure RowFits (ms : List VectorMonomial) (r : Row) : Prop where
  at0 : evaluate ms 0 (x r)=(data r).at0
  at1 : evaluate ms 1 (x r)=(data r).at1
  at2 : evaluate ms 2 (x r)=(data r).at2
  other0 : evaluate ms 0 (neg (x r))=(data r).at0
  other1 : evaluate ms 2 (neg (x r))=(data r).at1
  other2 : evaluate ms 1 (neg (x r))=(data r).at2

theorem scalar_observations (L : Point → T) (lin : Additive L) (ms : List VectorMonomial)
    (fits : ∀ r, RowFits ms r) : SignedObservations L (evalPolynomial (ms.map (asScalar L))) := by
  constructor
  · intro r; rw [← linear_evaluate L lin,(fits r).at0]
  · intro r; rw [← linear_evaluate L lin,(fits r).at1]
  · intro r; rw [← linear_evaluate L lin,(fits r).at2]
  · intro r; rw [← linear_evaluate L lin,(fits r).other0]
  · intro r; rw [← linear_evaluate L lin,(fits r).other1]
  · intro r; rw [← linear_evaluate L lin,(fits r).other2]

end W102.Sextic323.Interpolant
