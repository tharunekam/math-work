import OMAReductions.R_mo_511399_R2

/-!
Given seven square products, including the zero-input product, the following
formulas construct the divisor rows of the accepted reciprocal reduction.
-/

namespace W122.ReciprocalConverse

private lemma rowIdentities (a d e t m y T : ℕ)
    (hy : y^2=(a*t+1)*((a+d)*t+1)*((a+d+e)*t+1)) (hm : m*y=T) :
    let b := a+d
    let c := a+d+e
    let A := a*t+1
    let B := b*t+1
    let C := c*t+1
    let k := m*c*d*e*A
    let l := m*a*c*d*B*C
    let n := m*a*d*e*C
    let w := m*a*c*e*A*B
    let s := m*a*b*d*C^2
    k*l = T^2*a*c^2*d^2*e ∧
    n*w = T^2*a^2*c*d*e^2 ∧
    n+s=l ∧ k*w*s=n*l*(k+w) ∧
    l*(k+w)=T^2*a*b*c^2*d*e*A ∧
    l*w=T^2*a^2*c^2*d*e*B ∧
    w*s=T^2*a^2*b*c*d*e*C := by
  dsimp only
  have ht : T^2 = m^2*((a*t+1)*((a+d)*t+1)*((a+d+e)*t+1)) := by
    rw [← hm, mul_pow, hy]
  rw [ht]
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- The arithmetic input to R2.H2 follows from six prescribed positive marks.
Two positive gaps order the three coefficients and m clears the square roots. -/
theorem build (a d e T : ℕ) (ha : 0<a) (hd : 0<d) (he : 0<e)
    (z y m : Fin 7 → ℕ) (zero : z 0=0) (pos : ∀ i, 0<m i)
    (marks : ∀ i, (y i)^2=(a*z i+1)*((a+d)*z i+1)*((a+d+e)*z i+1))
    (common : ∀ i, m i*y i=T)
    (distinct : Function.Injective (fun i : Fin 6 => z i.succ))
    (positive : ∀ i : Fin 6, 0<z i.succ) : OMA.R_mo_511399_R2.H2 := by
  let b := a+d
  let c := a+d+e
  let A := fun i : Fin 7 => a*z i+1
  let B := fun i : Fin 7 => b*z i+1
  let C := fun i : Fin 7 => c*z i+1
  let k := fun i : Fin 7 => m i*c*d*e*A i
  let l := fun i : Fin 7 => m i*a*c*d*B i*C i
  let n := fun i : Fin 7 => m i*a*d*e*C i
  let w := fun i : Fin 7 => m i*a*c*e*A i*B i
  let s := fun i : Fin 7 => m i*a*b*d*(C i)^2
  let K := T^2*a*c^2*d^2*e
  let V := T^2*a^2*c*d*e^2
  let S := T^2*a^2*b*c^2*d*e
  have identities (i : Fin 7) :
      k i*l i=K ∧ n i*w i=V ∧ n i+s i=l i ∧ k i*w i*s i=n i*l i*(k i+w i) ∧
      l i*(k i+w i)=T^2*a*b*c^2*d*e*A i ∧
      l i*w i=T^2*a^2*c^2*d*e*B i ∧ w i*s i=T^2*a^2*b*c*d*e*C i :=
    rowIdentities a d e (z i) (m i) (y i) T (marks i) (common i)
  refine ⟨K,V,S,a,b,c,k,l,n,w,s,(fun i : Fin 6 => z i.succ),ha,?_,?_,
    distinct,positive,?_,?_,?_,?_,?_⟩
  · dsimp [b]; omega
  · dsimp [b,c]; omega
  · intro i
    obtain ⟨hK,hV,hs,hw,_⟩ := identities i
    have hm := pos i
    refine ⟨?_,?_,?_,hK,hV,hs,hw⟩
    · dsimp [l,c,B,C,b]; positivity
    · dsimp [n,C,c]; positivity
    · dsimp [w,c,A,B,b]; positivity
  · obtain ⟨_,_,_,_,h,_,_⟩ := identities 0
    rw [h]
    simp only [A,zero,Nat.mul_zero,Nat.zero_add,Nat.mul_one]
    dsimp [S]
    ring
  · obtain ⟨_,_,_,_,_,h,_⟩ := identities 0
    rw [h]
    simp only [B,zero,Nat.mul_zero,Nat.zero_add,Nat.mul_one]
    dsimp [S]
    ring
  · obtain ⟨_,_,_,_,_,_,h⟩ := identities 0
    rw [h]
    simp only [C,zero,Nat.mul_zero,Nat.zero_add,Nat.mul_one]
    dsimp [S]
    ring
  · intro i
    obtain ⟨_,_,_,_,h,_,_⟩ := identities i.succ
    obtain ⟨_,_,_,_,h0,_,_⟩ := identities 0
    rw [h,h0]
    simp only [A,zero,Nat.mul_zero,Nat.zero_add,Nat.mul_one]
    dsimp [S]
    ring


/-- Clearing denominators is explicit for seven rows, including the zero row. -/
theorem buildWithRoots (a d e : ℕ) (ha : 0<a) (hd : 0<d) (he : 0<e)
    (z y : Fin 7 → ℕ) (zero : z 0=0)
    (marks : ∀ i, (y i)^2=(a*z i+1)*((a+d)*z i+1)*((a+d+e)*z i+1))
    (distinct : Function.Injective (fun i : Fin 6 => z i.succ))
    (positive : ∀ i : Fin 6, 0<z i.succ) : OMA.R_mo_511399_R2.H2 := by
  let T := y 0*y 1*y 2*y 3*y 4*y 5*y 6
  let m : Fin 7 → ℕ := ![y 1*y 2*y 3*y 4*y 5*y 6,
    y 0*y 2*y 3*y 4*y 5*y 6,
    y 0*y 1*y 3*y 4*y 5*y 6,
    y 0*y 1*y 2*y 4*y 5*y 6,
    y 0*y 1*y 2*y 3*y 5*y 6,
    y 0*y 1*y 2*y 3*y 4*y 6,
    y 0*y 1*y 2*y 3*y 4*y 5]
  have hy (i : Fin 7) : 0<y i := by
    have hh : 0<(y i)^2 := by rw [marks i]; positivity
    exact Nat.pos_of_ne_zero (fun hz => by simp [hz] at hh)
  have hy0 := hy 0
  have hy1 := hy 1
  have hy2 := hy 2
  have hy3 := hy 3
  have hy4 := hy 4
  have hy5 := hy 5
  have hy6 := hy 6
  apply build a d e T ha hd he z y m zero
  · intro i
    fin_cases i <;> dsimp [m] <;> positivity
  · exact marks
  · intro i
    fin_cases i <;> simp [m,T] <;> ring
  · exact distinct
  · exact positive

/-- A sorted concrete witness for the original six-input problem supplies H2. -/
theorem fromSix (a b c : ℕ) (ha : 0<a) (hab : a<b) (hbc : b<c)
    (x : Fin 6 → ℕ) (distinct : Function.Injective x) (positive : ∀ i, 0<x i)
    (squareAt : ∀ i, IsSquare ((a*x i+1)*(b*x i+1)*(c*x i+1))) :
    OMA.R_mo_511399_R2.H2 := by
  classical
  let z : Fin 7 → ℕ := Fin.cases 0 x
  have allSquares (i : Fin 7) : IsSquare ((a*z i+1)*(b*z i+1)*(c*z i+1)) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [z]
    · simpa [z] using squareAt j
  choose y hy using allSquares
  have h1 : a+(b-a)=b := by omega
  have h2 : a+(b-a)+(c-b)=c := by omega
  apply buildWithRoots a (b-a) (c-b) ha (by omega) (by omega) z y
  · simp [z]
  · intro i
    rw [h2,h1]
    simpa [pow_two] using (hy i).symm
  · simpa [z] using distinct
  · simpa [z] using positive

end W122.ReciprocalConverse
