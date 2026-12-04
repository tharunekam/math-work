"""Produce small kernel-checkable divisor tables for the two first nontrivial orientation exceptions."""
from math import isqrt
from pathlib import Path


def generate(n, linear):
    fib = [0,1]
    while fib[-1] <= n:
        fib.append(fib[-2] + fib[-1])
    S = len(fib)-1
    T = next(i for i,f in enumerate(fib) if f*f > n)
    rows = []
    for s in range(S):
        row = []
        for t in range(T):
            r = n-fib[s]-fib[t]**2
            d = 0
            if (s>=2 and t>=2 and r>=3 and r%2 and fib[s]%2==linear):
                d = next(i for i in range(2,isqrt(r)+1) if r%i==0)
            row.append(str(d))
        rows.append('['+', '.join(row)+']')
    matrix = '[\n  '+',\n  '.join(rows)+'\n]'
    definition = f'private def divisors{n} : List (List ℕ) := {matrix}'
    theorem = f'''theorem exception_{n} (p s t : ℕ) (hp : p.Prime) (ho : Odd p)
    (hs : 1 < s) (ht : 1 < t) (hpar : Nat.fib s % 2 = {linear}) :
    p + Nat.fib s + Nat.fib t ^ 2 ≠ {n} := by
  apply orientation_certificate (S := {S}) (T := {T}) (ds := divisors{n}) hp ho hs ht hpar
  · decide
  · decide
  · decide'''
    return definition+'\n\n'+theorem+'\n'


prefix = '''module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.Prime.Basic

public section

namespace A154258.Orientation

private theorem orientation_certificate {n S T b p s t : ℕ} {ds : List (List ℕ)}
    (hp : p.Prime) (ho : Odd p) (hs : 1 < s) (ht : 1 < t)
    (hpar : Nat.fib s % 2 = b) (hS : n < Nat.fib S) (hT : n < Nat.fib T ^ 2)
    (cert : ∀ i : Fin S, ∀ j : Fin T, 1 < i.val → 1 < j.val → Nat.fib i.val % 2 = b →
      let r := n - (Nat.fib i.val + Nat.fib j.val ^ 2)
      let d := ((ds[i.val]?).getD [])[j.val]?.getD 0
      3 ≤ r → r % 2 = 1 → 2 ≤ d ∧ d < r ∧ r % d = 0) :
    p + Nat.fib s + Nat.fib t ^ 2 ≠ n := by
  intro he
  have hs' : s < S := by
    by_contra! h
    have := Nat.fib_mono h
    omega
  have ht' : t < T := by
    by_contra! h
    have := Nat.pow_le_pow_left (Nat.fib_mono h) 2
    omega
  have hres : n - (Nat.fib s + Nat.fib t ^ 2) = p := by omega
  obtain ⟨v, hv⟩ := ho
  have h2 := hp.two_le
  have hc := cert ⟨s,hs'⟩ ⟨t,ht'⟩ hs ht hpar
  dsimp only at hc
  rw [hres] at hc
  obtain ⟨hd, hlt, hmod⟩ := hc (by omega) (by omega)
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hmod) hd hlt hp

set_option maxRecDepth 30000
set_option maxHeartbeats 0

'''
src = prefix+generate(33068,0)+'\n'+generate(5368510,1)+'\n#print axioms exception_33068\n#print axioms exception_5368510\nend A154258.Orientation\n'
Path(__file__).with_name('Orientation.lean').write_text(src)
