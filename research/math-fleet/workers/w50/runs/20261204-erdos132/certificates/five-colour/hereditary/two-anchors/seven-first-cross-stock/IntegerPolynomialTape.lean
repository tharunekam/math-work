import FourSpokeCertificateCore
import Mathlib

namespace Erdos132.IntegerPolynomialTape

def val {R : Type*} [CommRing R] (z : R) : Row→R
  | [] => 0
  | c::r => (c:R)+z*val z r

@[simp] theorem val_clean {R : Type*} [CommRing R] (z : R) (p : Row) :
    val z (clean p)=val z p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    by_cases h : a=0 ∧ clean p=[]
    · have hp : val z p=0 := by simpa only [←ih,h.2,val]
      simp [clean,h,h.1,val,hp]
    · simp [clean,h,val,ih]

@[simp] theorem val_add {R : Type*} [CommRing R] (z : R) (p q : Row) :
    val z (add p q)=val z p+val z q := by
  induction p generalizing q with
  | nil => simp [add,val]
  | cons a p ih =>
    cases q with
    | nil => simp [add,val]
    | cons b q => simp [add,val,ih];ring

@[simp] theorem val_scale {R : Type*} [CommRing R] (z : R) (c : ℤ) (p : Row) :
    val z (scale c p)=(c:R)*val z p := by
  induction p with
  | nil => simp [scale,val]
  | cons a p ih => simp only [scale,List.map_cons,val,Int.cast_mul] at *;rw [ih];ring

@[simp] theorem val_mul {R : Type*} [CommRing R] (z : R) (p q : Row) :
    val z (mul p q)=val z p*val z q := by
  induction p with
  | nil => simp [mul,val]
  | cons a p ih => simp [mul,val,ih];ring

def eval {R : Type*} [CommRing R] (z w : R) : Table→R
  | [] => 0
  | c::p => val z c+w*eval z w p

@[simp] theorem eval_plus {R : Type*} [CommRing R] (z w : R) (p q : Table) :
    eval z w (plus p q)=eval z w p+eval z w q := by
  induction p generalizing q with
  | nil => simp [plus,eval]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,eval]
    | cons b q => simp [plus,eval,ih];ring

@[simp] theorem eval_neg {R : Type*} [CommRing R] (z w : R) (p : Table) :
    eval z w (p.map neg)= -eval z w p := by
  induction p with
  | nil => simp [eval]
  | cons a p ih => simp [neg,eval,ih];ring

@[simp] theorem eval_minus {R : Type*} [CommRing R] (z w : R) (p q : Table) :
    eval z w (minus p q)=eval z w p-eval z w q := by simp [minus,sub_eq_add_neg]

@[simp] theorem eval_timesRow {R : Type*} [CommRing R] (z w : R) (a : Row) (p : Table) :
    eval z w (timesRow a p)=val z a*eval z w p := by
  induction p with
  | nil => simp [timesRow,eval]
  | cons b p ih => simp only [timesRow,List.map_cons,eval,val_mul] at *;rw [ih];ring

@[simp] theorem eval_times {R : Type*} [CommRing R] (z w : R) (p q : Table) :
    eval z w (times p q)=eval z w p*eval z w q := by
  induction p with
  | nil => simp [times,eval]
  | cons a p ih => simp [times,eval,val,ih];ring

theorem eval_multiple {R : Type*} [CommRing R] (z w : R) (modulus : Row)
    (vanish : val z modulus=0) (p q : Table) (check : multiples modulus p q=true) :
    eval z w p=0 := by
  induction p generalizing q with
  | nil => rfl
  | cons a p ih =>
    cases q with
    | nil => simp [multiples] at check
    | cons b q =>
      obtain ⟨head,tail⟩ : clean a=clean (mul modulus b) ∧ multiples modulus p q=true := by
        simpa [multiples] using check
      have h:=congrArg (val z) head
      have zero : val z a=0 := by simpa [vanish] using h
      simp [eval,zero,ih q tail]

theorem factor_at {R : Type*} [CommRing R] (z w : R) {modulus : Row} (vanish : val z modulus=0)
    (f h g q : Table) (check : multiples modulus (minus f (times h g)) q=true) :
    eval z w f=eval z w h*eval z w g := by
  have yes:=eval_multiple z w modulus vanish _ q check
  simpa only [eval_minus,eval_times,sub_eq_zero] using yes

theorem eval_identical {R : Type*} [CommRing R] (z w : R) {modulus : Row} (vanish : val z modulus=0)
    {a b : Table} (checked : identical modulus a b=true) : eval z w a=eval z w b := by
  let delta:=minus a b
  have h:=eval_multiple z w modulus vanish delta (delta.map fun r=>propose modulus r.length r) checked
  simpa only [delta,eval_minus,sub_eq_zero] using h

theorem dual_excludes {R : Type*} [Field R] [CharZero R] (z w : R) {modulus : Row}
    (vanish : val z modulus=0) (f e : Table) (a : Dual) (passed : dualCheck modulus f e a=true)
    (first : eval z w f=0) (second : eval z w e=0) : False := by
  obtain ⟨⟨nonzero,check₁⟩,check₂⟩ :
      (a.integer≠0 ∧ identical modulus (plus (times a.u f) (times a.v e)) [a.lam]=true) ∧
        identical modulus [mul a.lam a.inverse] [[a.integer]]=true := by
    simpa [dualCheck,Bool.and_assoc,and_assoc] using passed
  have g:=eval_identical z w vanish check₁
  have h:=eval_identical z w vanish check₂
  have zero : val z a.lam=0 := by simpa [eval,first,second] using g.symm
  have c : (a.integer:R)=0 := by simpa [eval,val,zero] using h.symm
  exact nonzero (by exact_mod_cast c)

/-- A closed polynomial with an integer-list coefficient representation. -/
def polynomial {R : Type*} [CommRing R] (z : R) : Table→Polynomial R
  | [] => 0
  | c::r => Polynomial.C (val z c)+Polynomial.X*polynomial z r

@[simp] theorem poly_eval {R : Type*} [CommRing R] (z w : R) (p : Table) :
    (polynomial z p).eval w=eval z w p := by
  induction p with
  | nil => simp [polynomial,eval]
  | cons a p ih => simp [polynomial,eval,ih]

theorem val_map {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S) (z : R) (p : Row) :
    f (val z p)=val (f z) p := by
  induction p with
  | nil => simp [val]
  | cons a p ih => simp [val,ih]

theorem polynomial_map {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S) (z : R) (p : Table) :
    (polynomial z p).map f=polynomial (f z) p := by
  induction p with
  | nil => simp [polynomial]
  | cons a p ih => simp [polynomial,ih,val_map]

end Erdos132.IntegerPolynomialTape
#print axioms Erdos132.IntegerPolynomialTape.dual_excludes
#print axioms Erdos132.IntegerPolynomialTape.factor_at
#print axioms Erdos132.IntegerPolynomialTape.polynomial_map
