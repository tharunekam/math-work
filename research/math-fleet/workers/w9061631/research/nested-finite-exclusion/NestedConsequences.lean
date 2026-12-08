import NestedFactorWindow
import AdaptiveDivisors

/-! Consequences of the registered universal nested-divisor hypothesis alone.
The two linear shifts also bound prime-factor multiplicities outside class one. -/
namespace Sierpinski.NestedConsequences

open Sierpinski.NestedFactors
open Sierpinski.AdaptiveDivisors

def Nested (p : ℕ) : Prop :=
  ∀ s d : ℕ, 0<s → 0<d → d∣s*p+1 → ¬(5*s∣d+1 ∨ 5*s∣p+d)

private theorem transfer {p r s b : ℕ} (pp : p%5=1)
    (bp : b%5=4) (eq : 5*(s*p+1)=r*(p+b)) : r∣s*p+1 := by
  have pb : (p+b)%5=0 := by omega
  obtain ⟨m,hm⟩ := Nat.dvd_of_mod_eq_zero pb
  have mul := congrArg (fun z : ℕ => r*z) hm
  dsimp only at mul
  exact ⟨m,by nlinarith only [mul,eq]⟩

private theorem qmod {p r b : ℕ} (pp : p%5=1) (rp : r%5=4)
    (eq : (r*b)%5=p%5) : b%5=4 := by
  rw [Nat.mul_mod,rp,pp] at eq
  omega

/-- Every 4 mod 5 divisor of one of the three adaptive offsets constructs
a literal nested violation with the same divisor. -/
theorem adaptive_of_nested {p : ℕ} (pp : p%5=1) (h : Nested p) : Adaptive p := by
  intro r rp bad
  have rpos : 0<r := by omega
  rcases bad with h1 | h5 | hq
  · apply h 1 r (by decide) rpos (by simpa using h1)
    exact .inl (by simp only [Nat.mul_one]; exact Nat.dvd_of_mod_eq_zero (by omega))
  · obtain ⟨b,hb⟩ := h5
    have bp := qmod pp rp (show (r*b)%5=p%5 by rw [←hb]; omega)
    let s := (r+1)/5
    have s5 : 5*s=r+1 := by dsimp [s]; omega
    have sp : 0<s := by omega
    have times := congrArg (fun z : ℕ => z*p) s5
    dsimp only at times
    have eq : 5*(s*p+1)=r*(p+b) := by nlinarith only [times,hb]
    apply h s r sp rpos (transfer pp bp eq)
    exact .inl ⟨1,by simpa only [Nat.mul_one] using s5.symm⟩
  · obtain ⟨b,hb⟩ := hq
    have p2 : p^2%5=1 := by rw [pow_two,Nat.mul_mod,pp]; decide
    have bp := qmod pp rp (show (r*b)%5=p%5 by rw [←hb]; omega)
    let s := (p+r)/5
    have s5 : 5*s=p+r := by dsimp [s]; omega
    have sp : 0<s := by omega
    have times := congrArg (fun z : ℕ => z*p) s5
    dsimp only at times
    have eq : 5*(s*p+1)=r*(p+b) := by nlinarith only [times,hb]
    apply h s r sp rpos (transfer pp bp eq)
    exact .inr ⟨1,by simpa only [Nat.mul_one] using s5.symm⟩

/-- In particular no independently supplied adaptive hypothesis is needed for
any of the three normalized divisor class conclusions. -/
theorem registered_cofactors_of_nested {p : ℕ} (base : p%278460=1) (h : Nested p) :
    DivisorsOne 5 ((p+1)/2) ∧ DivisorsOne 5 ((p+5)/6) ∧ DivisorsOne 20 ((p^2+5)/6) := by
  have pp : p%5=1 := by rw [←Nat.mod_mod_of_dvd p (by decide : 5∣278460),base]
  exact registered_cofactors base (adaptive_of_nested pp h)

private theorem forbidden {F p M : ℕ} (pos : 1<F) (mp : 0<M)
    (eq : p+F=5*M) (h : Nested p) (q : ℕ) (div : q∣M) : q%F≠F-1 := by
  intro qm
  have hq : 0<q := Nat.pos_of_dvd_of_pos div mp
  have divF : F∣q+1 := by
    use q/F+1
    have id := Nat.mod_add_div q F
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have shift : 5*q∣p+F := by rw [eq]; exact Nat.mul_dvd_mul_left 5 div
  obtain ⟨s,d,hs,hd,sd,lo⟩ := shifted_factor (by omega : 0<F) hq divF shift
  exact h s d hs hd sd (.inl lo)

/-- The parent's 4-modulus premise already follows from nesting. -/
theorem four_of_nested (k : ℕ) (h : Nested (1260*k+1)) :
    ∀ q, q∣252*k+1 → q%4≠3 :=
  forbidden (F:=4) (by decide) (by omega) (by ring) h

private theorem classes {F B n : ℕ} (h : ∀ q, q∣B*n → q%F≠F-1)
    (hn : n%F=1) (d : ℕ) (div : d∣n) :
    ∃ e : ℕ, ((d%F)*(e%F))%F=1 ∧ d%F≠F-1 ∧ e%F≠F-1 ∧
      (B*(d%F))%F≠F-1 ∧ (B*(e%F))%F≠F-1 := by
  obtain ⟨e,he⟩ := div
  have hd : d∣B*n := ⟨B*e,by rw [he]; ring⟩
  have he' : e∣B*n := ⟨B*d,by rw [he]; ring⟩
  have bd : B*d∣B*n := ⟨e,by rw [he]; ring⟩
  have be : B*e∣B*n := ⟨d,by rw [he]; ring⟩
  refine ⟨e,by rw [←Nat.mul_mod,←he]; exact hn,h _ hd,h _ he',?_,?_⟩
  · simpa only [Nat.mul_mod_mod] using h _ bd
  · simpa only [Nat.mul_mod_mod] using h _ be

private theorem table9 : ∀ a b : Fin 9,
    (a.val*b.val)%9=1 → a.val≠8 → b.val≠8 → (2*a.val)%9≠8 → (2*b.val)%9≠8 →
    a.val=1 ∨ a.val=2 ∨ a.val=5 := by decide

private theorem table14 : ∀ a b : Fin 14,
    (a.val*b.val)%14=1 → a.val≠13 → b.val≠13 → (3*a.val)%14≠13 → (3*b.val)%14≠13 →
    a.val=1 ∨ a.val=3 ∨ a.val=5 := by decide

/-- Every divisor of the 9-offset cofactor lies in three classes under nesting. -/
theorem nine_of_nested (k : ℕ) (h : Nested (1260*k+1)) (d : ℕ) (hd : d∣126*k+1) :
    d%9=1 ∨ d%9=2 ∨ d%9=5 := by
  have all := forbidden (F:=9) (M:=2*(126*k+1)) (by decide) (by omega) (by ring) h
  obtain ⟨e,prod,a,b,c,f⟩ := classes all (by omega) d hd
  exact table9 ⟨d%9,Nat.mod_lt _ (by decide)⟩ ⟨e%9,Nat.mod_lt _ (by decide)⟩ prod a b c f

/-- Every divisor of the 14-offset cofactor lies in three classes under nesting. -/
theorem fourteen_of_nested (k : ℕ) (h : Nested (1260*k+1)) (d : ℕ) (hd : d∣84*k+1) :
    d%14=1 ∨ d%14=3 ∨ d%14=5 := by
  have all := forbidden (F:=14) (M:=3*(84*k+1)) (by decide) (by omega) (by ring) h
  obtain ⟨e,prod,a,b,c,f⟩ := classes all (by omega) d hd
  exact table14 ⟨d%14,Nat.mod_lt _ (by decide)⟩ ⟨e%14,Nat.mod_lt _ (by decide)⟩ prod a b c f

end Sierpinski.NestedConsequences
