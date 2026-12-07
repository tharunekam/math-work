prelude
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.List.Basic
import Init.Data.List.Lemmas
/-! Four-level simple-prime path bounds for @ApolloLaboratory's two-marked valuation-six branch. -/
namespace E1052Next8192
private inductive Reject where
  | nil
  | node (n divisor : Nat) (below above : Reject)
private def valid : Reject → Bool
  | .nil => true
  | .node x d l r => decide (1 < d ∧ d < x ∧ x%d = 0) && valid l && valid r
private def rejected : Reject → Nat → Bool
  | .nil, _ => false
  | .node x _ l r, n =>
    if n < x then rejected l n else if x < n then rejected r n else true
private theorem genuine (t : Reject) (h : valid t = true) (n : Nat) (hn : rejected t n = true) :
    ∃ d, 1 < d ∧ d < n ∧ n%d = 0 := by
  induction t with
  | nil => simp [rejected] at hn
  | node x d l r il ir =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases lt : n < x
    · exact il h.1.2 (by simpa [rejected,lt] using hn)
    by_cases gt : x < n
    · exact ir h.2 (by simpa [rejected,lt,gt] using hn)
    have eq : x = n := by omega
    exact ⟨d,eq ▸ h.1.1⟩
private def table : Reject := (.node 27264991 13 (.node 1704061 587 (.node 310765 5 (.node 114175 5 (.node 38845 5 (.node 31735 5 (.node 28543 17 .nil .nil) (.node 32767 7 .nil .nil)) (.node 77695 5 (.node 53251 11 .nil .nil) .nil)) (.node 253885 5 (.node 213007 53 (.node 159745 5 .nil .nil) .nil) (.node 270721 11 (.node 262141 11 .nil .nil) .nil))) (.node 1015543 211 (.node 507775 5 (.node 319495 5 (.node 310783 11 .nil .nil) (.node 456703 13 .nil .nil)) (.node 638983 139 (.node 621535 5 .nil .nil) .nil)) (.node 1243063 89 (.node 1082887 13 (.node 1048567 13 .nil .nil) .nil) (.node 1277983 7 (.node 1243135 5 .nil .nil) .nil)))) (.node 5111935 5 (.node 4062205 5 (.node 2555935 5 (.node 2097145 5 (.node 1826815 5 .nil .nil) (.node 2097151 7 .nil .nil)) (.node 4062175 5 (.node 3538561 13 .nil .nil) .nil)) (.node 4815937 7 (.node 4331551 7 (.node 4194295 5 .nil .nil) .nil) (.node 4972543 29 (.node 4972255 5 .nil .nil) .nil))) (.node 11875195 5 (.node 8388541 7 (.node 7307263 17 (.node 6816247 29 .nil .nil) (.node 8124415 5 .nil .nil)) (.node 8388607 47 (.node 8388583 7 .nil .nil) .nil)) (.node 19263751 13 (.node 14154253 197 (.node 13632505 5 .nil .nil) .nil) (.node 20447743 19 (.node 19890175 5 .nil .nil) .nil))))) (.node 134217463 19 (.node 48483517 23 (.node 32497663 11 (.node 29229055 5 (.node 27265021 7 (.node 27265015 5 .nil .nil) (.node 28308511 7 .nil .nil)) (.node 32497645 5 (.node 32323963 7 .nil .nil) .nil)) (.node 33554431 31 (.node 33554365 5 (.node 33554335 5 .nil .nil) .nil) (.node 47500783 11 (.node 34652413 5821 .nil .nil) .nil))) (.node 71247601 12119 (.node 56617015 5 (.node 54530047 11 (.node 54530023 31 .nil .nil) (.node 56616985 5 .nil .nil)) (.node 67108333 17 (.node 64995295 5 .nil .nil) .nil)) (.node 113233981 7 (.node 113233975 5 (.node 109060063 7 .nil .nil) .nil) (.node 134216671 229 (.node 129990583 37 .nil .nil) .nil)))) (.node 536869855 5 (.node 268433335 5 (.node 218120173 197 (.node 142495207 17 (.node 138609655 5 .nil .nil) (.node 218120095 5 .nil .nil)) (.node 226468063 5783 (.node 226467943 13 .nil .nil) .nil)) (.node 452935903 7 (.node 436240351 569 (.node 284990407 13 .nil .nil) .nil) (.node 519962335 5 (.node 452935927 19 .nil .nil) .nil))) (.node 2147466685 5 (.node 905871775 5 (.node 569980831 7 (.node 554438623 307 .nil .nil) (.node 872480695 5 .nil .nil)) (.node 1811743711 41 (.node 1139961631 587 .nil .nil) .nil)) (.node 27919382263 37 (.node 8589866743 17 (.node 6979845565 5 .nil .nil) .nil) (.node 111677529055 5 (.node 34359466975 5 .nil .nil) .nil))))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem table_good : valid table = true := by decide +kernel

def primePass (p : Nat) : Bool := !rejected table p
theorem false_has_divisor {p : Nat} (h : primePass p = false) :
    ∃ d, 1 < d ∧ d < p ∧ p%d = 0 := by
  apply genuine table table_good p
  simpa [primePass] using h

private def scale : Nat := 1000000000000000
private def threshold : Nat := 8192
private def cutoff : Nat := 2^26
private def ceilDiv (n d : Nat) := (n+d-1)/d
private def full (q : Nat) := ceilDiv (scale*(2*q-1)) (q*(q-1))
private def mass : Nat → Nat → Nat
  | 0, q => full q
  | d+1, q => ceilDiv scale q +
      [2*q-1,8*q-1,32*q-1].foldl
        (fun best x => if primePass x then max best (mass d x) else best) (full (62*q-1))
private def cells (m : Nat) : List Nat :=
  (List.range 26).foldl (fun acc j =>
    let n := 2^(j+1)*m-1
    if threshold ≤ n ∧ n < cutoff ∧ n%3 = 1 ∧ primePass n = true then n::acc else acc) []
private def rootMass (m : Nat) : Nat :=
  (cells m).foldl (fun a q => a+mass 4 q) 0
private def topMass (labels : List Nat) : Nat :=
  labels.foldl (fun x d => [1,13313,39937].foldl (fun y m =>
    (cells (d*m)).foldl (fun a q => max a (mass 4 q)) y) x) 0
private def pureMass : Nat := [1,13313,39937].foldl (fun s m => s+rootMass m) 0
private def small3967 := topMass [3967,3967*223,3967*607,3967*223*607]
private def small223 := topMass [223,3967*223,223*607,3967*223*607]
private def small607 := topMass [607,3967*607,223*607,3967*223*607]
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem pureMass_verified : pureMass = 25453375097 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem small3967_verified : small3967 = 8131665950 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem small223_verified : small223 = 672316126 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem small607_verified : small607 = 58128666485 := by decide +kernel

#print axioms false_has_divisor
#print axioms pureMass_verified
#print axioms small3967_verified
#print axioms small223_verified
#print axioms small607_verified
end E1052Next8192

/-! Exact closed rational bounds on all remaining roots of the simple-prime forest. -/
namespace E1052NextTail8192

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
private def T : Nat := 8192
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
  25453375097 + corrected k 3967 8131665950 + corrected k 223 672316126 + corrected k 607 58128666485 +
    roundUp (mul alpha (add (add ⟨4,cap⟩ (unknown k)) high))

private def expected : Nat → Nat
  | 5 => 184672617939
  | 6 => 241420578075
  | 7 => 213147476281
  | 8 => 190016286962
  | 9 => 170741327632
  | 10 => 154432568468
  | 11 => 140454308536
  | 12 => 128340388710
  | 13 => 117741203540
  | 14 => 108389416915
  | 15 => 100077107043
  | 16 => 92640129536
  | _ => 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem every_bound : ∀ j : Fin 12,
    total (j.val+5) = expected (j.val+5) ∧
      (j.val+5 = 5 ∨ 8 ≤ j.val+5 → 1000000*total (j.val+5) < 197*scale) := by decide +kernel

#print axioms every_bound
end E1052NextTail8192
