"""Emit kernel-checked prime and representation witnesses for the 33-input factorial block."""
from argparse import ArgumentParser
from math import prod
from pathlib import Path
import json

def proof_file(imports, body, audits=()):
    return ("module\n\n" + "".join("public import "+m+"\n" for m in imports) +
            "\npublic section\nnamespace A154258.Block.Lucas\n\n" + "\n\n".join(body) +
            "\n\nend A154258.Block.Lucas\n" +
            "".join("\n#print axioms A154258.Block.Lucas."+n+"\n" for n in audits))

def emit(cert, target):
    data=json.loads(cert.read_text())
    target.mkdir(parents=True,exist_ok=True)
    nodes={int(p):[(int(q),int(e)) for q,e,_ in row] for p,row in data["lucas"].items()}
    terminals={q for row in nodes.values() for q,_ in row}.difference(nodes)
    leaves=sorted(terminals)
    lower=[f"theorem p{p} : Nat.Prime {p} := by decide" for p in leaves]
    (target/"LucasLeaves.lean").write_text(proof_file(["LucasCheck"], lower))
    last="LucasLeaves"
    ordered=sorted(nodes)
    for start in range(0,len(ordered),12):
        body=[]
        for p in ordered[start:start+12]:
            factors=[q for q,e in nodes[p] for _ in range(e)]
            assert all(q<p for q in factors) and prod(factors)==p-1
            a=2
            while pow(a,p-1,p)!=1 or any(pow(a,(p-1)//q,p)==1 for q,_ in nodes[p]):
                a+=1
            term="PrimeList.nil"
            for q in reversed(factors):
                term=f"(PrimeList.cons p{q} {term})"
            body.append(f"theorem p{p} : Nat.Prime {p} :=\n  prime_of_checks {p} {a} {factors} (by decide)\n    {term} (by decide) (by decide) (by decide)")
        name=f"LucasGroup{start//12:02d}"
        (target/(name+".lean")).write_text(proof_file([last],body))
        last=name
    begin=int(data["witnesses"][0][0])
    end=int(data["upper"])
    assert end-begin==data['h']==32 and data['c']==64
    body=["def Represents (n : Nat) : Prop := ∃ p s t : Nat, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧\n  (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t^2 = n"]
    for i,(n,p,s,t,_) in enumerate(data["witnesses"]):
        assert int(n)==begin+i
        body.append(f"theorem rep{i:02d} : Represents {n} := by\n  exact ⟨{p},{s},{t},p{p},Nat.odd_iff.mpr (by decide),by decide,by decide,\n    by first | exact Or.inl (Nat.odd_iff.mpr (by decide)) | exact Or.inr (Nat.odd_iff.mpr (by decide)),by decide⟩")
    theorem=f"theorem represents_block (n : Nat) (lo : {begin} ≤ n) (hi : n ≤ {end}) : Represents n := by\n"
    for i in range(32):
        theorem+=f"  by_cases h{i} : n = {begin+i}\n  · exact h{i} ▸ rep{i:02d}\n"
    theorem+=f"  have hn : n = {end} := by omega\n  exact hn ▸ rep32"
    body.append(theorem)
    body.append(f"""theorem no_small_shift (n c : Nat) (lo : {begin} ≤ n) (hi : n ≤ {end})
    (hc : 2 ≤ c) (hc' : c ≤ 64) : ¬ (n - c).Prime := by
  let d := {end} - n + c
  have dl : 2 ≤ d := by dsimp [d]; omega
  have dh : d < 97 := by dsimp [d]; omega
  have tbl : (List.range 97).all (fun k => decide (k < 2 ∨ k ∣ {end})) = true := by decide
  have h := of_decide_eq_true (List.all_eq_true.mp tbl d (List.mem_range.mpr dh))
  have dv : d ∣ {end} := h.resolve_left (by omega)
  have rem : d ∣ n-c := by
    rw [show n-c = {end} - d by dsimp [d]; omega]
    exact Nat.dvd_sub dv (dvd_refl d)
  intro prime
  rcases (Nat.dvd_prime prime).mp rem with h | h <;> omega""")
    (target/"HardBlock.lean").write_text(proof_file([last,"Mathlib.Data.Nat.Fib.Basic"],body,["represents_block","no_small_shift"]))

if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("certificate",type=Path)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    emit(args.certificate,args.output)
