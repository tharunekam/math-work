"""Render the exact (modulus zero) segment chain for either large W844 endpoint."""
from math import isqrt
from pathlib import Path
import argparse

CASES = {3:(11092009835083,22302,3330467,2498),4:(30110134441897,31111,5487271,3350)}
S = 262144

def render(endpoint, rows, out, selected=None):
    x,Y,K,pi_y = CASES[endpoint]
    def primes(n):
        a=bytearray(b'\x01')*(n+1)
        a[0:2]=bytes(2)
        for i in range(2,isqrt(n)+1):
            if a[i]: a[i*i::i]=bytes((n-i*i)//i+1)
        return [i for i in range(2,n+1) if a[i]]
    FL=primes(Y-1)
    assert len(FL)==pi_y
    blocks = list(range(0,len(rows)-1,4))
    start = f"""import ExactP2Base
open Finset H2Masks H2Primes H2TargetOrd H2TargetRank H2P2 H2Blocks H1Gen

namespace W844.P2H{endpoint}
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def primeTable : List ℕ := [{','.join(map(str,FL))}]
private theorem table_ok : PrimeList {Y-1} primeTable := by
  have he : primeTable = primes {Y-1} := by decide +kernel
  rw [he]\n  exact primes_ok (by decide) (by decide)
private theorem sieve_ok {{t : ℕ}} (h : 1 ≤ t ∧ t ≤ {Y}) :
    PrimeList (t-1) (filt t primeTable) :=
  filt_ok table_ok (by omega) h.1
private theorem prime_rank : Nat.primeCounting {Y-1} = {pi_y} :=
  (primeCount_list table_ok).trans (by decide +kernel)
abbrev C := Q {x} {Y} {K} 262144 0
private theorem cut : ({pi_y}:ℤ) ≡ (Nat.primeCounting ({Y}-1) : ℤ) [ZMOD 0] := by
  change ({pi_y}:ℤ) ≡ (Nat.primeCounting {Y-1} : ℤ) [ZMOD 0]
  rw [prime_rank] <;> rfl
theorem advance (a n t : ℕ) (u v : V) (h : C a u)
    (hb : 3 ≤ t ∧ t ≤ {Y} := by decide)
    (ht : t = {Y} ∨ (t ≤ {Y} ∧ {Y} ≤ 2*(a*262144)+1 ∧ 2*((a+n)*262144) < t^2) := by decide)
    (he : run (H1P2E.p2stepE {x} {Y} {K} 262144 0 2400 {pi_y} (filt t primeTable) (filt 2400 primeTable)) a u n = v := by decide +kernel) :
    C (a+n) v :=
  H1P2E.blockE (sieve_ok (t := t) (by omega)) (sieve_ok (t := 2400) (by decide))
    hb.1 (by decide) (by decide) (by decide) ht cut (by decide) (by decide) h he
"""
    def pair(row): return f"({row[1]},{row[2]})"
    chunks=[]
    if selected:
        for b in selected:
            a=min(b,len(rows)-2)
            n=1
            t=min(Y,isqrt(2*(a+n)*S)+1) if a else Y
            chunks.append(f"theorem sample{a} (h : C {a} {pair(rows[a])}) : C {a+n} {pair(rows[a+n])} :=\n  advance {a} {n} {t} _ _ h\n#print axioms sample{a}\n")
    else:
        chunks.append("theorem state0 : C 0 (0,0) := Q_zero _ _ _ _ _\n")
        for a in blocks:
            n=min(4,len(rows)-1-a)
            t=min(Y,isqrt(2*(a+n)*S)+1) if a else Y
            chunks.append(f"theorem state{a+n} : C {a+n} {pair(rows[a+n])} := advance {a} {n} {t} _ _ state{a}\n")
        n,_,total,_=rows[-1]
        chunks.append(f"""theorem exact_sum :
    ∑ p ∈ P2set {Y} {K}, ((1 + Nat.primeCounting ({x} / p) : ℕ) : ℤ) = {total} := by
  have h := p2_final state{n} (by
    intro p hp
    simp only [P2set, Finset.mem_filter, Finset.mem_Ico] at hp
    have bound := Nat.div_le_div_left (a := {x}) hp.1.1 (by decide : 0 < {Y})
    exact lt_of_le_of_lt (Nat.div_le_div_right (Nat.div_le_div_right (Nat.add_le_add_right bound 1))) (by decide))
  simpa [Int.ModEq] using h
#print axioms exact_sum
""")
    out.write_text(start+"\n".join(chunks)+f"\nend W844.P2H{endpoint}\n")

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("endpoint",type=int,choices=CASES);p.add_argument("rows",type=Path);p.add_argument("out",type=Path)
    p.add_argument("--sample",type=int,nargs="+")
    a=p.parse_args()
    rows=[list(map(int,l.split())) for l in a.rows.read_text().splitlines()]
    assert all(n==r[0] and len(r)==4 for n,r in enumerate(rows))
    render(a.endpoint,rows,a.out,a.sample)
