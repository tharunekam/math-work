#!/usr/bin/env python3
"""Partition the same SmallCRTData statements into bounded, axiom-free Lean jobs."""
import argparse
import math
import os
from pathlib import Path
import re
import subprocess

NS = "Erdos203Work.PeriodicDiagonal.SmallCRT"
ROWS = [(1,3,3,4),(2,1,2,6),(1,26,28,36),(14,1,7,16),(24,1,25,30),
        (1,4,8,12),(17,35,40,48),(1,13,10,18),(4,3,11,36),(1,8,3,10),
        (1,6,35,60),(1,56,55,180),(95,91,44,120)]


def histogram(q):
    weights = {}
    for k in range(q):
        for l in range(q):
            mask = sum(1 << j for j, (a,b,c,n) in enumerate(ROWS)
                       if (a*k + b*l - c) % math.gcd(n,q) == 0)
            weights[mask] = weights.get(mask,0) + 1
    return sorted(weights.items())


def module(imports, declarations):
    return ("\n".join("import "+name for name in imports) + "\n\nnamespace "+NS
            + "\n\nset_option maxRecDepth 32768\nset_option maxHeartbeats 0\n\n"
            + "\n\n".join(declarations) + "\n\nend "+NS+"\n")


def cases(theorem, introduction, variable, facts, args=""):
    return (theorem + " := by\n  " + introduction + "\n  fin_cases " + variable
            + "\n" + "\n".join("  · exact " + fact + args for fact in facts))


def partition(source, destination, chunk):
    original = source.read_text()
    core = original
    facts, finish = [], []
    hist = {q:histogram(q) for q in [16,9,5]}
    for q, profile in hist.items():
        kind = len(profile)
        for name in [f"tags{q}",f"counts{q}"]:
            core, replacements = re.subn(r"^theorem "+name+r" :[^\n]*(?:\n    [^\n]+)? := by decide\n",
                                         "",core,flags=re.M)
            if replacements != 1:
                raise ValueError("cannot locate "+name)
        tags = []
        for k in range(q):
            name = f"scTags{q}Row{k}"
            tags.append(name)
            facts.append(f"theorem {name} : ∀ l : Fin {q}, ∀ i : Fin 13,\n"
                         f"    (labels{q} (tag{q} ({k},l))).testBit i.val = "
                         f"localOK {q} ({k},l) i := by decide")
        finish.append(cases(f"theorem tags{q} : ∀ x : Point {q}, ∀ i : Fin 13,\n"
                            f"    (labels{q} (tag{q} x)).testBit i.val = localOK {q} x i",
                            "rintro ⟨k,l⟩ i","k",tags," l i"))
        counts = []
        for i in range(kind):
            name = f"scMass{q}Index{i}"
            counts.append(name)
            facts.append(f"theorem {name} : mass tag{q} {i} = weights{q} {i} := by decide")
        finish.append(cases(f"theorem counts{q} : ∀ s : Fin {kind}, mass tag{q} s = weights{q} s",
                            "intro s","s",counts))

    extra = []
    for prefix, label, expected, low, high in [("base","compressed_exact",320976,0,1),
                                               ("lift","compressed_lift_exact",87721920,33,253)]:
        statement = "compressedCount" if prefix == "base" else "compressedLift"
        core, replacements = re.subn(r"(?:^set_option maxRecDepth 32768 in\n"
                                     r"set_option maxHeartbeats 0 in\n)?^theorem "+label
                                     +r" :[^\n]+ := by decide\n","",core,flags=re.M)
        if replacements != 1:
            raise ValueError("cannot locate "+label)
        totals = []
        names = []
        for i,(m,w) in enumerate(hist[16]):
            value = w*sum(w9*w5*(high if m&m9&m5 else low)
                          for m9,w9 in hist[9] for m5,w5 in hist[5])
            totals.append(value)
            name = f"sc{prefix.capitalize()}Index{i}"
            names.append(name)
            facts.append(f"theorem {name} : {prefix}Slice {i} = {value} := by decide")
        if sum(totals) != expected:
            raise ValueError("bad "+prefix+" input table")
        extra.append(f"def {prefix}Slice (a : Fin 28) : ℕ :=\n  weights16 a * "
                     f"(∑ b : Fin 23, weights9 b * (∑ c : Fin 9, weights5 c * "
                     f"(if common a b c = 0 then {low} else {high})))")
        extra.append(f"def {prefix}Reference : Fin 28 → ℕ :=\n  !["+
                     ", ".join(str(v) for v in totals)+"]")
        finish.append(cases(f"private theorem {prefix}Rows : ∀ a : Fin 28, "
                            f"{prefix}Slice a = {prefix}Reference a","intro a","a",names))
        finish.append(f"theorem {label} : {statement} = {expected} := by\n"
                      f"  change (∑ a : Fin 28, {prefix}Slice a) = {expected}\n"
                      f"  simp_rw [{prefix}Rows]\n  decide")

    ending = "end "+NS
    core = core.replace(ending,"\n\n".join(extra)+"\n\n"+ending)
    destination.mkdir(parents=True,exist_ok=True)
    def write(name,body):
        (destination/(name+".lean")).write_text(body)
    write("SCDefinitions",core)
    batches = []
    for start in range(0,len(facts),chunk):
        name = f"SCBatch{start//chunk:03d}"
        batches.append(name)
        write(name,module(["SCDefinitions"],facts[start:start+chunk]))
    write("SmallCRTData",module(batches,finish))
    modules = ["SCDefinitions",*batches,"SmallCRTData"]
    (destination/"modules.txt").write_text("\n".join(modules)+"\n")
    return modules


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source",type=Path)
    parser.add_argument("output",type=Path)
    parser.add_argument("--chunk",type=int,default=4)
    parser.add_argument("--lean",help="run each job sequentially with this Lean executable")
    args = parser.parse_args()
    if args.chunk<1 or args.source.parent.resolve()==args.output.resolve():
        parser.error("use a positive chunk size and a separate build directory")
    modules = partition(args.source,args.output,args.chunk)
    if not args.lean:
        return
    env = os.environ.copy()
    existing = [str(Path(p).resolve()) for p in env.get("LEAN_PATH","").split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join([str(args.output.resolve()),*existing])
    for name in modules:
        print(name,flush=True)
        subprocess.run([args.lean,"-o",name+".olean",name+".lean"],
                       cwd=args.output,env=env,check=True)


if __name__ == "__main__":
    main()
