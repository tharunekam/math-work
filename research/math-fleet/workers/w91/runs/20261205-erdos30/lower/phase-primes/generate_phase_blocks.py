#!/usr/bin/env python3
"""Emit kernel certificates for consecutive prime rows of W91's phase archive.

Usage: python3 generate_phase_blocks.py fifth-phases-65536.txt OUT --last 127
"""
import argparse
import hashlib
import math
from pathlib import Path

ARCHIVE_DIGEST = "b03260849bdf5d96adc93365f5652503e65673084cd99d9d6c10edf7dfe5aec1"

def factors(n):
    result = []
    d = 2
    while d*d <= n:
        e = 0
        while n % d == 0:
            n //= d
            e += 1
        if e:
            result.append((d, e))
        d = 3 if d == 2 else d+2
    if n > 1:
        result.append((n, 1))
    return result

def matrix_power(p, t, n, m):
    def mul(x, y):
        a,b,c,d = x
        e,f,g,h = y
        return ((a*e+b*g)%p, (a*f+b*h)%p, (c*e+d*g)%p, (c*f+d*h)%p)
    value = (1,0,0,1)
    base = (0,(-n)%p,1,t)
    while m:
        if m % 2:
            value = mul(value, base)
        base = mul(base, base)
        m //= 2
    return value[0],value[2]

def order_trace(p, t, n, m):
    a,b = 1,0
    terms = []
    for bit in bin(m)[2:]:
        a,b = (a*a-n*b*b)%p, (2*a*b+t*b*b)%p
        if bit == "1":
            a,b = (-n*b)%p, (a+t*b)%p
        terms.append(f"({'true' if bit == '1' else 'false'},pt {a} {b})")
    if (a,b) != matrix_power(p,t,n,m):
        raise ValueError(f"power mismatch at {p}, {m}")
    return "[" + ",".join(terms) + "]", (a,b)

def window(p, t, n, u, v, length, width):
    a,b = u,v
    chunks = []
    for start in range(0,length,width):
        size = min(width,length-start)
        for i in range(size):
            if a == 1:
                raise ValueError(f"window hit at {p}, {start+i}")
            a,b = b,(t*b-n*a)%p
        chunks.append(f"({size},{a},{b})")
    return "[" + ",".join(chunks) + "]"

def theorem(row,width):
    p,q,k,h,t,n,u,v = row
    if q != p or k != 1 or h or factors(p) != [(p,1)]:
        raise ValueError(f"invalid prime row for {p}")
    if any(z not in range(p) for z in (t,n,u,v)) or not (u or v):
        raise ValueError(f"invalid field coordinates for {p}")
    m = p*p-1
    length = 2*p+3
    top,end = order_trace(p,t,n,m)
    if end != (1,0) or length > m:
        raise ValueError(f"invalid full power or length for {p}")
    fac = factors(m)
    if math.prod(d**e for d,e in fac) != m:
        raise ValueError(f"incomplete integer factors at {p}")
    cuts = []
    for d,e in fac:
        trace,end = order_trace(p,t,n,m//d)
        if end == (1,0):
            raise ValueError(f"order not primitive at {p}, divisor {d}")
        cuts.append(f"  ⟨{d},{e},{trace}⟩")
    checkpoints = window(p,t,n,u,v,length,width)
    return f"""namespace P{p}

private abbrev Q := QuadraticAlgebra (ZMod {p}) (-{n}) {t}
private def pt (a b : ℕ) : Q := ⟨a,b⟩
private def top : List (Bool × Q) := {top}
private def cuts : List (Cut Q) := [
{(","+chr(10)).join(cuts)}]
private def blocks : List (ℕ × (ZMod {p} × ZMod {p})) :=
  {checkpoints}

theorem interval : {p} ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 ({m-length} : ℕ)) := by
  letI : Fact (Nat.Prime {p}) := ⟨by decide⟩
  have hc := checks_of_traces (QuadraticAlgebra.omega : Q) {m} top cuts
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact W91.CertifiedPhaseWindow.interval_of_checks {p} (by decide) (ZMod.card {p})
    {t} {n} {u} {v} hc (by decide) {length} (by decide)
    (W91.CertifiedPhaseBlocks.avoid_of_chunks _ _ _ _ _ blocks (by decide) (by decide))

end P{p}
"""

def write(path, content):
    data = content.encode()
    if path.exists() and path.read_bytes() != data:
        raise ValueError(f"existing output differs at {path}")
    path.write_bytes(data)
    print(f"{path.name} {len(data)} {hashlib.sha256(data).hexdigest()}")

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("archive",type=Path)
    ap.add_argument("output",type=Path)
    ap.add_argument("--first",type=int,default=7)
    ap.add_argument("--last",type=int,default=127)
    ap.add_argument("--block",type=int,default=8)
    ap.add_argument("--per-file",type=int,default=7)
    args = ap.parse_args()
    if not 7 <= args.first <= args.last <= 65536 or min(args.block,args.per_file) < 1:
        ap.error("range must be within 7..65536 and sizes must be positive")
    raw = args.archive.read_bytes()
    if hashlib.sha256(raw).hexdigest() != ARCHIVE_DIGEST:
        ap.error("incorrect archive digest")
    table = [tuple(map(int,line.split())) for line in raw.splitlines()]
    rows = [r for r in table if r[2] == 1 and args.first <= r[0] <= args.last]
    if [r[0] for r in rows] != [p for p in range(args.first,args.last+1) if factors(p) == [(p,1)]]:
        raise ValueError("prime coverage mismatch")
    if not rows:
        ap.error("range contains no archived prime")
    args.output.mkdir(parents=True,exist_ok=True)
    names = []
    for i in range(0,len(rows),args.per_file):
        group = rows[i:i+args.per_file]
        name = f"PhasePrimeRows{group[0][0]}To{group[-1][0]}"
        names.append(name)
        write(args.output/(name+".lean"),
              "import CertifiedPhasePrimeRows\n\nnamespace W91.PhaseArchive\n\n"
              "open W91.CertifiedPhasePrimeRows\n\nset_option maxRecDepth 16000\n\n"+
              "\n".join(theorem(r,args.block) for r in group)+"\nend W91.PhaseArchive\n")
    if args.last <= 1024:
        ps = [r[0] for r in rows]
        S = "{"+",".join(map(str,ps))+"}"
        binder = " | ".join("rfl" for _ in ps)
        dispatch = "\n".join(f"  · exact P{p}.interval" for p in ps)
        name = f"PhasePrimeRange{args.first}To{args.last}"
        content = "\n".join("import "+n for n in names)+f"""

namespace W91.PhaseArchive

set_option maxRecDepth 16000 in
theorem fifth_prime_range_{args.first}_{args.last} (p : ℕ) (hlo : {args.first} ≤ p)
    (hhi : p ≤ {args.last}) (hp : p.Prime) :
    p ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 ((p-1)^2-5)) := by
  have table : ∀ j : Fin {args.last+1}, {args.first} ≤ j.val → j.val.Prime →
      j.val ∈ ({S} : Finset ℕ) := by decide
  have hm := table ⟨p,by omega⟩ hlo hp
  change p ∈ ({S} : Finset ℕ) at hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with {binder}
{dispatch}

end W91.PhaseArchive
"""
        write(args.output/(name+".lean"),content)
    print(f"prime_rows={len(rows)} window_sites={sum(2*r[0]+3 for r in rows)}")

if __name__ == "__main__":
    main()
