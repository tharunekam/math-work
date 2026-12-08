import EllipticTrace

namespace A154258.Elliptic

/-- One bitwise scalar step, recorded in the residue ring of the candidate. -/
structure Step (R : Type*) where
  twice : Bool
  inverse : R
  slope : R
  x : R
  y : R

def CheckedTail {R : Type*} [CommRing R] (a bx byy : R) (q : ℕ) :
    ℕ → R → R → List (Step R) → Prop
  | k,x,y,[] => k+1=q ∧ x=bx ∧ y= -byy
  | k,x,y,e::es =>
    let u := if e.twice then x else bx
    let v := if e.twice then y else byy
    ValidAdd a x y u v e.slope e.inverse e.x e.y ∧
      CheckedTail a bx byy q (if e.twice then k+k else k+1) e.x e.y es

instance tailDec {R : Type*} [CommRing R] [DecidableEq R] (a bx byy : R) (q : ℕ)
    (k : ℕ) (x y : R) (steps : List (Step R)) :
    Decidable (CheckedTail a bx byy q k x y steps) := by
  induction steps generalizing k x y with
  | nil => unfold CheckedTail; infer_instance
  | cons e es ih =>
    unfold CheckedTail
    let _ := ih (if e.twice then k+k else k+1) e.x e.y
    infer_instance

theorem chain_sound {R F : Type*} [CommRing R] [Field F] [DecidableEq F]
    (f : R →+* F) {a b bx byy : R} {q : ℕ}
    {P : (shortCurve (f a) (f b)).Point} (base : Encodes (f a) (f b) (f bx) (f byy) P)
    {k : ℕ} {x y : R} (current : Encodes (f a) (f b) (f x) (f y) (k • P))
    {steps : List (Step R)} (checked : CheckedTail a bx byy q k x y steps) : q • P=0 := by
  induction steps generalizing k x y with
  | nil =>
    obtain ⟨rfl,rfl,rfl⟩ := checked
    rw [succ_nsmul]
    apply inverse_sum base
    simpa only [map_neg] using current
  | cons e es ih =>
    change ValidAdd a x y (if e.twice then x else bx) (if e.twice then y else byy)
      e.slope e.inverse e.x e.y ∧ _ at checked
    obtain ⟨step,tail⟩ := checked
    cases branch : e.twice with
    | false =>
      simp only [branch,Bool.false_eq_true,if_false] at step tail
      apply ih (k:=k+1) (x:=e.x) (y:=e.y) ?_ tail
      rw [succ_nsmul]
      exact add_sound current base (valid_map f step)
    | true =>
      simp only [branch,if_true] at step tail
      apply ih (k:=k+k) (x:=e.x) (y:=e.y) ?_ tail
      rw [add_nsmul]
      exact add_sound current current (valid_map f step)

theorem survives {R F : Type*} [CommRing R] [Field F] [DecidableEq F] (f : R →+* F)
    {a b x y w : R} {q : ℕ} {steps : List (Step R)}
    (eqn : y^2=x^3+a*x+b) (unit : (2*y)*w=1)
    (chain : CheckedTail a x y q 1 x y steps) :
    ∃ P : (shortCurve (f a) (f b)).Point, q • P=0 ∧ P≠0 := by
  obtain ⟨P,base,nonzero⟩ := start_point (a:=f a) (b:=f b) (x:=f x) (y:=f y) (w:=f w)
    (by simpa using congrArg f eqn) (by simpa only [map_mul, map_one, hom_two] using congrArg f unit)
  exact ⟨P,chain_sound f base (k:=1) (by simpa only [one_nsmul] using base) chain,nonzero⟩

#print axioms chain_sound
#print axioms survives
end A154258.Elliptic
