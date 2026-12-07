prelude
import Init.Omega
import Init.Data.Nat.Lemmas
/-! Exact closed rational bounds on all remaining roots of the simple-prime forest. -/
namespace E1052RootTail

private structure Q where
  n : Nat
  d : Nat
private def c (x : Nat) : Q := ⟨x,1⟩
private def add (x y : Q) : Q := ⟨x.n*y.d+y.n*x.d,x.d*y.d⟩
private def sub (x y : Q) : Q := ⟨x.n*y.d-y.n*x.d,x.d*y.d⟩
private def mul (x y : Q) : Q := ⟨x.n*y.n,x.d*y.d⟩
private def quot (x y : Q) : Q := ⟨x.n*y.d,x.d*y.n⟩
private def one := c 1
private def scale : Nat := 1000000000000000
private def T : Nat := 3968
private def cap : Nat := 2^26
private def roundUp (x : Q) : Nat := (scale*x.n + x.d-1)/x.d
private def s : Q := add ⟨1,13313⟩ ⟨1,39937⟩
private def u (k : Nat) : Q :=
  let f1 : Q := ⟨13314,13311-k⟩
  let f2 : Q := ⟨39938,39935-k⟩
  quot (sub (quot ⟨2101,2097⟩ (mul f1 f2)) one) (c (k+3))
private def floorBound : Nat → Nat
  | 5 => 7248
  | 6 => 8967
  | 7 => 11068
  | 8 => 13692
  | 9 => 17064
  | 10 => 21557
  | 11 => 27840
  | 12 => 37251
  | 13 => 52899
  | 14 => 84061
  | 15 => 176488
  | 16 => 10977163
  | _ => 0
private def alpha : Q := ⟨2*T-1,T-1⟩
private def rel : Q := ⟨T+1,T⟩
private def unknownProducts (k : Nat) :=
  quot (u k) (mul (sub (sub one s) (u k)) (sub one s))
private def singlePlus : Nat := 93461639715357977769163558199606896584051237541638188580280321
private def unknown (k : Nat) : Q :=
  if k=5 then
    mul rel (add (add (quot (u k) (c 3)) ⟨1,3*singlePlus⟩)
      (mul ⟨2,3⟩ (sub (unknownProducts k) (u k))))
  else mul rel (mul ⟨2,3⟩ (unknownProducts k))
private def high : Q :=
  mul rel (mul ⟨2,3⟩ (quot (mul s s) (sub one s)))
private def corrected (k r tab : Nat) : Nat :=
  max tab (roundUp (quot alpha (c (min cap (2*r*floorBound k-1)))))
private def total (k : Nat) : Nat :=
  210554164241 + corrected k 31 27429598632 + corrected k 223 85118881 + corrected k 607 58128666485 +
    roundUp (mul alpha (add (add ⟨4,cap⟩ (unknown k)) high))

private def expected : Nat → Nat
  | 5 => 389035771392
  | 6 => 445676172760
  | 7 => 417302617330
  | 8 => 394089262510
  | 9 => 374745818231
  | 10 => 358379100579
  | 11 => 344351163262
  | 12 => 332194183537
  | 13 => 321557655157
  | 14 => 312204045573
  | 15 => 303890115368
  | 16 => 296451688160
  | _ => 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem every_bound : ∀ j : Fin 12,
    total (j.val+5) = expected (j.val+5) ∧
      1000000*total (j.val+5) < 449*scale := by decide +kernel

#print axioms every_bound
end E1052RootTail
