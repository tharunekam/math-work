"""Generate complete classical Lucas certificates from two independently certified winners."""
import json
import math
import pathlib
import subprocess
import sys

SMALL = 300
source = pathlib.Path(sys.argv[1])
out = pathlib.Path(sys.argv[2])
out.mkdir(parents=True, exist_ok=True)
packets = json.loads(source.read_text())
nodes = {}

def factor_minus_one(p):
    result = subprocess.run(
        ["gp","-f","-q"], input=f"F=factor({p-1});for(i=1,matsize(F)[1],print(F[i,1],\" \",F[i,2]))\nquit\n",
        text=True,capture_output=True,timeout=3000)
    if result.returncode or result.stderr.strip():
        raise RuntimeError((p,result.returncode,result.stderr))
    pairs = [tuple(map(int,line.split())) for line in result.stdout.splitlines() if line.strip()]
    if math.prod(q**e for q,e in pairs)!=p-1 or any(q<2 or e<1 for q,e in pairs):
        raise ValueError((p,pairs))
    return pairs

def certificate(p):
    if p<=SMALL:
        assert p>=2 and all(p%q for q in range(2,math.isqrt(p)+1))
        return
    if p in nodes:return
    factors=factor_minus_one(p)
    for q,_ in factors:certificate(q)
    a=next(a for a in range(2,10000) if pow(a,p-1,p)==1 and
           all(pow(a,(p-1)//q,p)!=1 for q,_ in factors))
    nodes[p]=(a,factors)
    print("certified",p,flush=True)

for packet in packets:certificate(int(packet["p"]))
names={p:f"prime_{i}" for i,p in enumerate(nodes)}
lines=["import Mathlib.NumberTheory.LucasPrimality","import Mathlib.Tactic.ReduceModChar",
       "import Mathlib.Tactic.NormNum.Prime","","namespace A154258.Winning44",
       "set_option maxRecDepth 1000000","set_option maxHeartbeats 0",""]
for p,(a,factors) in nodes.items():
    parts=[str(q) if e==1 else f"({q}^{e})" for q,e in factors]
    prod=parts[-1]
    for part in reversed(parts[:-1]):prod=f"{part}*({prod})"
    lines.extend([f"theorem {names[p]} : Nat.Prime {p} := by",
       f"  apply lucas_primality {p} ({a} : ZMod {p})",
       f"  · change ({a} : ZMod {p}) ^ {p-1} = 1","    reduce_mod_char",
       "  · intro q hq hd", f"    have hits : q ∣ {prod} := by",
       f"      rw [show ({prod} : Nat) = {p}-1 by decide +kernel]","      exact hd"])
    multi=len(parts)>1
    if multi:
        lines += ["    simp only [hq.dvd_mul] at hits","    rcases hits with "+" | ".join(f"h{i}" for i in range(len(parts)))]
    for i,(q,e) in enumerate(factors):
        lead="    · " if multi else "    "
        pad="      " if multi else "    "
        h=f"h{i}" if multi else "hits"
        proof=names[q] if q>SMALL else "by norm_num"
        lines.extend([lead+f"have f : Nat.Prime {q} := {proof}",
            pad+f"have dv : q ∣ {q} := "+(h if e==1 else "hq.dvd_of_dvd_pow "+h),
            pad+"have eqn := ((Nat.dvd_prime f).mp dv).resolve_left hq.ne_one",pad+"subst q",
            pad+f"change ({a} : ZMod {p}) ^ {(p-1)//q} ≠ 1",
            pad+f"rw [show ({a} : ZMod {p}) ^ {(p-1)//q} = {pow(a,(p-1)//q,p)} by reduce_mod_char] <;> decide +kernel"])
    lines.append("")
for i,packet in enumerate(packets):
    p=int(packet["p"]);lines.append(f"theorem winning_{i} : Nat.Prime {p} := {names[p]}")
lines+=["","end A154258.Winning44"]+[f"#print axioms A154258.Winning44.winning_{i}" for i in range(len(packets))]
(out/"WinningPrimes44.lean").write_text("\n".join(lines)+"\n")
(out/"lucas-44.json").write_text(json.dumps({str(p):{"a":str(a),"factors":[[str(q),e] for q,e in fs]}
                              for p,(a,fs) in nodes.items()},indent=2)+"\n")
exact=["import WinningPrimes44","import LowerOrdinary44","","namespace A154258.Exact44",""]
for i,packet in enumerate(packets):
    n,p,t=packet["n"],packet["p"],packet["t"]
    exact.extend([f"theorem least_ordinary_{i} :",
      f"    (∃ p t : Nat, p.Prime ∧ Odd p ∧ 1<t ∧ (Odd (Nat.fib 44) ∨ Odd (Nat.fib t)) ∧",
      f"      p+Nat.fib 44+Nat.fib t^2={n}) ∧",
      f"    ∀ p s t : Nat, p.Prime → Odd p → 1<s → 1<t → (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) →",
      f"      p+Nat.fib s+Nat.fib t^2={n} → 44≤s := by",
      f"  obtain ⟨eqn,odd,eligible⟩ := A154258.Lower44.winning_identity_{i}",
      f"  exact ⟨⟨{p},{t},A154258.Winning44.winning_{i},odd,by decide,Or.inl eligible,eqn⟩,",
      f"    fun _ _ _ hp ho hs ht he h => A154258.Lower44.no_earlier_{i} hp ho hs ht he h⟩",""])
exact+=["end A154258.Exact44"]+[f"#print axioms A154258.Exact44.least_ordinary_{i}" for i in range(len(packets))]
(out/"ExactOrdinary44.lean").write_text("\n".join(exact)+"\n")
