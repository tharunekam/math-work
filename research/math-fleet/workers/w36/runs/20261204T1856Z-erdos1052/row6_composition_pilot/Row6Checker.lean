import ThmAChecker

/-!
# Gap certificates for a fixed repeated part `K = z^e` (PROVEN row 6): the checker (no Mathlib)

Configuration: `Q` a finite set of odd primes `≠ z` with `(z^e+1) ∏_{p∈Q} (p+1) ∣ 2^B z^e ∏_{p∈Q} p`.
Claim checked: `ρ(K) ρ(Q) ≤ 2 - 1/N` or `ρ(K) ρ(Q) > 2`, `ρ(K) = 1 + z^-e`.

State `(rts, c, n, d, L)`: `rts` = roots of `Q ∩ [1, L)` (members with no parent below `L` and not dividing `z^e+1`),
`c = e - Σ_{p ∈ Q, p < L} v_z(p+1)`, `n = (z^e+1) ∏ (p+1)`, `d = z^e ∏ p` over `Q ∩ [1, L)`.

* `U` : `n/d > 2`.
* `T` : tail bound `n/d · P/(P-4) · ∏_r hh(max(L, 2r-1)) · hh(L)^c ≤ 2 - 1/N`, `P = 2^(log2 L + 1)`.
* `A L' ws t` : every candidate `2^b z^j ∏S - 1` (`S ⊆ rts`, `j ≤ c`) in `[L, L')` is `z` or has a divisor in `ws`.
* `K S j b t1 t2` : `L + 1 = 2^b z^j ∏S`; `t1`: `L ∈ Q`, `t2`: `L ∉ Q`.
* `O o` : `1 < o < L`, `o` odd, `o ∣ z^e+1`, `z ∤ o`, `gcd(o, d) = 1`: impossible (a prime of `o` must be in `Q`).
-/

namespace Row6

open ThmA (lprod subl TnOf TdOf)

inductive Cert where
  | U : Cert
  | T : Cert
  | A (L' : Nat) (ws : List Nat) (t : Cert) : Cert
  | K (S : List Nat) (j b : Nat) (t1 t2 : Cert) : Cert
  | O (o : Nat) : Cert

structure Params where
  z : Nat
  e : Nat
  N : Nat

def tailOk (P : Params) (rts : List Nat) (c n d L : Nat) : Bool :=
  decide (4 ≤ L) &&
  decide (n * (2 ^ (Nat.log2 L + 1) * TnOf rts L * (L + 1) ^ c) * P.N
      ≤ (2 * P.N - 1) * d * ((2 ^ (Nat.log2 L + 1) - 4) * TdOf rts L * (L - 1) ^ c))

def candTest (P : Params) (y L L' : Nat) (ws : List Nat) : Bool :=
  !(decide (L ≤ y) && decide (y < L')) || (y == P.z) ||
    ws.any fun f => decide (1 < f) && decide (f < y) && (y % f == 0)

def candLoop (P : Params) (D L L' : Nat) (ws : List Nat) : Nat → Bool
  | 0 => candTest P (2 ^ 0 * D - 1) L L' ws
  | b + 1 => decide (2 ^ (b + 1) * D ≤ L) ||
      (candTest P (2 ^ (b + 1) * D - 1) L L' ws && candLoop P D L L' ws b)

def candOk (P : Params) (rts : List Nat) (c L L' : Nat) (ws : List Nat) : Bool :=
  (subl rts).all fun S => (List.range (c + 1)).all fun j =>
    candLoop P (P.z ^ j * lprod S) L L' ws (Nat.log2 (L' / (P.z ^ j * lprod S)) + 1)

def check (P : Params) : Cert → List Nat → Nat → Nat → Nat → Nat → Bool
  | .U, _, _, n, d, _ => decide (2 * d < n)
  | .T, rts, c, n, d, L => tailOk P rts c n d L
  | .A L' ws t, rts, c, n, d, L => decide (L ≤ L') && candOk P rts c L L' ws && check P t rts c n d L'
  | .K S j b t1 t2, rts, c, n, d, L =>
      (2 ^ b * (P.z ^ j * lprod S) == L + 1) && S.all (fun s => rts.contains s) && decide (j ≤ c) &&
      check P t1 (rts.filter (fun r => !S.contains r) ++ (if (P.z ^ P.e + 1) % L == 0 then [] else [L]))
        (c - j) (n * (L + 1)) (d * L) (L + 1) &&
      check P t2 rts c n d (L + 1)
  | .O o, _, _, _, d, L =>
      decide (1 < o) && decide (o < L) && (o % 2 == 1) && ((P.z ^ P.e + 1) % o == 0) &&
      (o % P.z != 0) && (Nat.gcd o d == 1)

def run (P : Params) (cert : Cert) : Bool :=
  check P cert [] P.e (P.z ^ P.e + 1) (P.z ^ P.e) 3

end Row6
