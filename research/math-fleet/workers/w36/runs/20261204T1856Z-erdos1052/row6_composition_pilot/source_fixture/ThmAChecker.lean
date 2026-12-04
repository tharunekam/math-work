/-!
# Theorem A: the certificate checker (no Mathlib; only core `Nat` and `List` operations)

A certificate is a binary tree.  A node is checked against a state `(rts, n, d, L)`:
`rts` = roots of the truncated configuration `Q ∩ [1, L)`, `n = ∏ (p+1)`, `d = ∏ p` over it.

* `U`  : `n/d > 2` and `n/d - 2 ≥ UN/UD`.
* `T`  : the tail bound certifies `rho < 2 - 1/NN`.
* `A L' ws t` : every candidate prime `2^b * ∏ S - 1` (`S ⊆ rts`) in `[L, L')` has a nontrivial
  divisor listed in `ws`; continue with `t` at level `L'`.
* `K S b t1 t2` : `L = 2^b * ∏ S - 1` is a candidate; `t1` handles `L ∈ Q`, `t2` handles `L ∉ Q`.
-/

namespace ThmA

inductive Cert where
  | U : Cert
  | T : Cert
  | A (L' : Nat) (ws : List Nat) (t : Cert) : Cert
  | K (S : List Nat) (b : Nat) (t1 t2 : Cert) : Cert

def lprod : List Nat → Nat
  | [] => 1
  | a :: l => a * lprod l

def subl : List Nat → List (List Nat)
  | [] => [[]]
  | a :: l => subl l ++ (subl l).map (fun s => a :: s)

def NN : Nat := 17645000000
def UN : Nat := 3279440713572311808638054941250
def UD : Nat := 10889035739830310474041831533497555295967

def TnOf (rts : List Nat) (L : Nat) : Nat := lprod (rts.map (fun r => max L (2 * r - 1) + 1))
def TdOf (rts : List Nat) (L : Nat) : Nat := lprod (rts.map (fun r => max L (2 * r - 1) - 1))

def tailOk (rts : List Nat) (n d L : Nat) : Bool :=
  decide (4 ≤ L) &&
  decide (n * (2 ^ (Nat.log2 L + 1) * TnOf rts L) * NN
      < (2 * NN - 1) * d * ((2 ^ (Nat.log2 L + 1) - 4) * TdOf rts L))

def candTest (y L L' : Nat) (ws : List Nat) : Bool :=
  !(decide (L ≤ y) && decide (y < L')) ||
    ws.any fun f => decide (1 < f) && decide (f < y) && (y % f == 0)

/-- tests the candidates `2^b * D - 1` for `b = B, B-1, …`, stopping once `2^b * D ≤ L`. -/
def candLoop (D L L' : Nat) (ws : List Nat) : Nat → Bool
  | 0 => candTest (2 ^ 0 * D - 1) L L' ws
  | b + 1 => decide (2 ^ (b + 1) * D ≤ L) ||
      (candTest (2 ^ (b + 1) * D - 1) L L' ws && candLoop D L L' ws b)

def candOk (rts : List Nat) (L L' : Nat) (ws : List Nat) : Bool :=
  (subl rts).all fun S => candLoop (lprod S) L L' ws (Nat.log2 (L' / lprod S) + 1)

def check : Cert → List Nat → Nat → Nat → Nat → Bool
  | .U, _, n, d, _ => decide (2 * d < n) && decide (UN * d ≤ (n - 2 * d) * UD)
  | .T, rts, n, d, L => tailOk rts n d L
  | .A L' ws t, rts, n, d, L => decide (L ≤ L') && candOk rts L L' ws && check t rts n d L'
  | .K S b t1 t2, rts, n, d, L =>
      (2 ^ b * lprod S == L + 1) && S.all (fun s => rts.contains s) &&
      check t1 (rts.filter (fun r => !S.contains r) ++ [L]) (n * (L + 1)) (d * L) (L + 1) &&
      check t2 rts n d (L + 1)

end ThmA
