import Init

namespace A087597.W125.RepdigitQuadratics

structure Entry where
  digit : Nat
  seed : Nat
  a : Nat
  bPlus : Nat
  bMinus : Nat
  cMinus : Nat
  den : Nat
  cover : List Nat

def entries : List Entry := [
  ⟨1, 3, 188552152000, 0, 50003599950, 215218855, 333333333, [7, 11]⟩,
  ⟨1, 4, 18855215200000, 0, 166666666500, 215218855, 333333333, [7, 11]⟩,
  ⟨1, 5, 1885521520000000, 0, 4999639995000, 215218855, 333333333, [13, 13]⟩,
  ⟨1, 6, 188552152000000000, 0, 16630306650000, 215218855, 333333333, [11, 13]⟩,
  ⟨1, 7, 18855215200000000000, 0, 496363639500000, 215218855, 333333333, [13, 11]⟩,
  ⟨1, 8, 1885521520000000000000, 0, 1303030305000000, 215218855, 333333333, [11, 7]⟩,
  ⟨1, 9, 188552152000000000000000, 0, 13636363590000000, 215218855, 333333333, [41, 31, 31, 271, 41]⟩,
  ⟨1, 10, 18855215200000000000000000, 0, 503636359500000000, 215218855, 333333333, [11, 13]⟩,
  ⟨8, 3, 21521885500000, 266663030400, 0, 215218855, 333333333, [19, 7]⟩,
  ⟨8, 4, 2152188550000000, 0, 1333336932000, 215218855, 333333333, [11, 7]⟩,
  ⟨8, 5, 215218855000000000, 0, 39999999960000, 215218855, 333333333, [7, 11]⟩,
  ⟨8, 6, 21521885500000000000, 0, 133332973200000, 215218855, 333333333, [7, 7]⟩,
  ⟨8, 7, 2152188550000000000000, 0, 3999963636000000, 215218855, 333333333, [7, 11]⟩,
  ⟨8, 8, 215218855000000000000000, 0, 13329696960000000, 215218855, 333333333, [11, 13]⟩,
  ⟨8, 9, 21521885500000000000000000, 93696969600000000, 0, 215218855, 333333333, [7, 19]⟩,
  ⟨8, 11, 215218855000000000000000000000, 13329696960000000000, 0, 215218855, 333333333, [11, 13]⟩]

def entry (i : Fin 16) : Entry := entries.getD i.val ⟨0,0,0,0,0,0,1,[]⟩

def lhs (s : Entry) (x y : Nat) := s.den*y*y + 8*(s.bMinus*x+s.cMinus)
def rhs (s : Entry) (x : Nat) := 8*(s.a*x*x+s.bPlus*x)+s.den
private def radix := 1000000000
private def primeAt (s : Entry) (r : Nat) := s.cover.getD r 1

private def Cong (p a b : Nat) := a%p=b%p
private theorem same (p a : Nat) : Cong p a a := rfl
private theorem plus {p a b c d : Nat} (h : Cong p a b) (j : Cong p c d) :
    Cong p (a+c) (b+d) := by
  unfold Cong at *
  rw [Nat.add_mod a c, Nat.add_mod b d, h, j]
private theorem times {p a b c d : Nat} (h : Cong p a b) (j : Cong p c d) :
    Cong p (a*c) (b*d) := by
  unfold Cong at *
  rw [Nat.mul_mod a c, Nat.mul_mod b d, h, j]

private theorem left_congr {p x z y u : Nat} (s : Entry) (hx : Cong p x z) (hy : Cong p y u) :
    Cong p (lhs s x y) (lhs s z u) :=
  plus (times (times (same p s.den) hy) hy)
    (times (same p 8) (plus (times (same p s.bMinus) hx) (same p s.cMinus)))

private theorem right_congr {p x z : Nat} (s : Entry) (hx : Cong p x z) :
    Cong p (rhs s x) (rhs s z) :=
  plus (times (same p 8) (plus (times (times (same p s.a) hx) hx) (times (same p s.bPlus) hx)))
    (same p s.den)

private theorem periodic (x e L p : Nat) (hp : 1<p) (h : x^L%p=1) :
    x^e%p = x^(e%L)%p := by
  have hpow : (x^L)^(e/L)%p = 1 := by
    rw [Nat.pow_mod (x^L), h, Nat.one_pow, Nat.mod_eq_of_lt hp]
  have dec : x^e=x^(e%L)*(x^L)^(e/L) := by
    calc x^e = x^(e%L+L*(e/L)) := congrArg (fun f => x^f) (Nat.mod_add_div e L).symm
         _ = _ := by rw [Nat.pow_add, Nat.pow_mul]
  rw [dec, Nat.mul_mod, hpow, Nat.mul_one, Nat.mod_mod]

set_option maxRecDepth 12000 in
private theorem checked : ∀ (i : Fin 16) (r : Fin (entry i).cover.length),
    let s := entry i
    let p := primeAt s r.val
    1<p ∧ radix^s.cover.length%p=1 ∧
      ∀ y : Fin p, lhs s (radix^r.val%p) y.val%p ≠ rhs s (radix^r.val%p)%p := by decide

/-- For every exponent in each of sixteen certified digit/seed rows,
the discriminant equation has no natural square root. -/
theorem impossible (i : Fin 16) (e y : Nat) :
    lhs (entry i) (1000000000^e) y ≠ rhs (entry i) (1000000000^e) := by
  intro eq
  let s := entry i
  let L := s.cover.length
  have pos : 0<L := (by decide : ∀ i : Fin 16, 0<(entry i).cover.length) i
  let r : Fin L := ⟨e%L, Nat.mod_lt _ pos⟩
  let p := primeAt s r.val
  have hc := checked i r
  let z := radix^r.val%p
  have hx : Cong p (radix^e) z := by
    unfold Cong
    exact (periodic radix e L p hc.1 hc.2.1).trans (Nat.mod_mod _ _).symm
  have hy : Cong p y (y%p) := (Nat.mod_mod _ _).symm
  have he := congrArg (fun n => n%p) eq
  have hl := left_congr s hx hy
  have hr := right_congr s hx
  exact hc.2.2 ⟨y%p,Nat.mod_lt _ (Nat.lt_trans (by decide : 0<1) hc.1)⟩ (hl.symm.trans (he.trans hr))

#print axioms A087597.W125.RepdigitQuadratics.impossible
end A087597.W125.RepdigitQuadratics
