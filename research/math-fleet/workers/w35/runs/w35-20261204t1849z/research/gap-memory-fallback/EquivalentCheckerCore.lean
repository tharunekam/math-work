import Init

/-! Memory-only contingency. The original pure checker is reproduced unchanged from
Mason Hargrave, version 6, DOI 10.5281/zenodo.24734755. Primary STATEMENT.md:
code Apache-2.0, prose CC BY 4.0. This file adds an alternative evaluation
strategy and proves agreement for every certificate and state. It does not
evaluate the production certificate or assert a new catalogue theorem. -/
namespace MemoryFallback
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


-- Enumerate exactly the same products without constructing a list of subsets.
def allProducts (f : Nat → Bool) : List Nat → Nat → Bool
  | [], t => f t
  | a :: xs, t => allProducts f xs t && allProducts f xs (t*a)

theorem allProducts_eq (f : Nat → Bool) (xs : List Nat) (t : Nat) :
    allProducts f xs t = (subl xs).all (fun s => f (t*lprod s)) := by
  induction xs generalizing t with
  | nil => simp [allProducts, subl, lprod]
  | cons a xs ih => simp [allProducts, subl, List.all_append, ih, Function.comp_def, lprod, Nat.mul_assoc]

theorem cand_projection (f : Nat → Bool) (xs : List Nat) :
    allProducts f xs 1 = (subl xs).all (fun s => f (lprod s)) := by
  simpa using allProducts_eq f xs 1

def candOkStream (rts : List Nat) (L L' : Nat) (ws : List Nat) : Bool :=
  allProducts (fun D => candLoop D L L' ws (Nat.log2 (L'/D)+1)) rts 1

theorem candOkStream_eq (rts : List Nat) (L L' : Nat) (ws : List Nat) :
    candOkStream rts L L' ws = candOk rts L L' ws :=
  cand_projection (fun D => candLoop D L L' ws (Nat.log2 (L'/D)+1)) rts

def checkStream : Cert → List Nat → Nat → Nat → Nat → Bool
  | .U, _, n, d, _ => decide (2 * d < n) && decide (UN * d ≤ (n - 2 * d) * UD)
  | .T, rts, n, d, L => tailOk rts n d L
  | .A L' ws t, rts, n, d, L => decide (L ≤ L') && candOkStream rts L L' ws && checkStream t rts n d L'
  | .K S b t1 t2, rts, n, d, L =>
      (2 ^ b * lprod S == L + 1) && S.all (fun s => rts.contains s) &&
      checkStream t1 (rts.filter (fun r => !S.contains r) ++ [L]) (n * (L + 1)) (d * L) (L + 1) &&
      checkStream t2 rts n d (L + 1)


theorem checkStream_eq (c : Cert) (rts : List Nat) (n d L : Nat) :
    checkStream c rts n d L = check c rts n d L := by
  induction c generalizing rts n d L with
  | U => rfl
  | T => rfl
  | A L' ws t ih => simp only [checkStream, check, candOkStream_eq, ih]
  | K S b t1 t2 ih1 ih2 => simp only [checkStream, check, ih1, ih2]

theorem transfer_cert_ok (c : Cert) (h : checkStream c [] 1 1 3 = true) :
    check c [] 1 1 3 = true :=
  (checkStream_eq c [] 1 1 3).symm.trans h

#print axioms checkStream_eq
#print axioms transfer_cert_ok
end MemoryFallback
