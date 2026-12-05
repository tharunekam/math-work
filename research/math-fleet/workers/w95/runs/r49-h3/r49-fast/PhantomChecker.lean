/-! Arithmetic checker for the fixed phantom prime. The interval pruning design is
adapted from M. Hargrave's archive (Zenodo 24713536), ThmAChecker.lean and
proofs/verify-thmC/zsearch.py. The fixed abundance window, linear tail bound,
and explicit divisor-witness certificate are specific to this file. -/
namespace Phantom167

def z : Nat := 167772161
def scale : Nat := 1000000000000

inductive Cert where
  | over
  | tail
  | advance (next : Nat) (ws : List Nat) (rest : Cert)
  | choose (yes no : Cert)

def subproducts : List Nat → List Nat
  | [] => [1]
  | r :: rs => let ds := subproducts rs; ds ++ ds.map (r * ·)

def candTest (y l h : Nat) (ws : List Nat) : Bool :=
  decide (y < l ∨ h ≤ y ∨ y = z) ||
    ws.any fun f => decide (1 < f ∧ f < y ∧ y % f = 0)

def candLoop (D l h : Nat) (ws : List Nat) : Nat → Bool
  | 0 => true
  | b + 1 => decide (2 ^ (b+1) * D ≤ l) ||
     (candTest (2 ^ (b+1) * D - 1) l h ws && candLoop D l h ws b)

/-- A prime of the form 2^b*d−1 below h has 2*d≤h.
Discard larger subset products before doing any interval arithmetic. -/
def boundedProducts (h : Nat) : List Nat → List Nat
  | [] => [1]
  | r :: rs =>
    let ds := boundedProducts h rs
    ds ++ (ds.filter (fun d => decide (2*r*d ≤ h))).map (r * ·)

def valueGap (v l h : Nat) (ws : List Nat) : Bool :=
  decide (h < 2*v) || candLoop v l h ws (Nat.log2 (h/v)+1)

def gap (roots : List Nat) (l h : Nat) (ws : List Nat) : Bool :=
  decide (l ≤ h ∧ h ≤ z ^ 2) &&
    (boundedProducts h roots).all fun d =>
      [d, z * d].all fun v =>
        valueGap v l h ws

def tailOK (roots : List Nat) (num den l : Nat) : Bool :=
  let M := l-1
  let k := 2 * roots.length + 12
  decide (k < M ∧ 2*M ≤ z^2 ∧ num*M*scale < den*(M-k)*(2*scale-1))

def takeRoots (roots : List Nat) (x : Nat) : List Nat :=
  roots.filter (fun r => decide ((x+1) % r ≠ 0)) ++ [x]

def check : Cert → List Nat → Nat → Nat → Nat → Bool
  | .over, _, n, d, _ => decide (2*d ≤ n)
  | .tail, rs, n, d, l => tailOK rs n d l
  | .advance h ws t, rs, n, d, l => gap rs l h ws && check t rs n d h
  | .choose t u, rs, n, d, l =>
      check t (takeRoots rs l) (n*(l+1)) (d*l) (l+1) && check u rs n d (l+1)

end Phantom167

namespace Phantom167

theorem advance_checked {rs n d l h ws t} (hp : gap rs l h ws = true)
    (ht : check t rs n d h = true) : check (.advance h ws t) rs n d l = true :=
  by simp [check, hp, ht]

theorem choose_checked {rs n d l t u} (hyes : check t (takeRoots rs l) (n*(l+1)) (d*l) (l+1) = true)
    (hno : check u rs n d (l+1) = true) : check (.choose t u) rs n d l = true :=
  by simp [check, hyes, hno]

end Phantom167
