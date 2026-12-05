"""Build the authentic cut DAG and its geometric eight-seed conclusion from all numerical modules."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import zipfile

STAND_SHA = "e6e7b74fb6ed720a8ceba5b0e8fe2860eb4241524c6e9f44f97c79d9ecbb4474"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def write_link_source(stand, out):
    matches = list(re.finditer(r"(?m)^def s(\d+) : State := [^\n]*\n", stand))
    if [int(x[1]) for x in matches] != list(range(221)):
        raise ValueError("Unexpected states")
    starts = [m.start() for m in matches] + [stand.index("\ndef eightSeeds :", matches[-1].end())]
    modules = [f"GreenChunk{i:03d}" for i in range(6,221)]
    body = ["".join("import "+m+"\n" for m in modules), "namespace GreenHitting\n"]
    for n,m in enumerate(matches):
        block = stand[m.end():starts[n+1]]
        deps = re.search(r"refuteChunk s\d+ \[([^]]*)\]", block)[1]
        if n>=6 and not deps:
            continue
        # W02's six original objects are unavailable in the new shared state environment.
        # Re-elaborate their archived bodies exactly; every later predicate has its own receipt.
        if n>=6:
            if block.count("(by decide +kernel)") != 1:
                raise ValueError(f"Expected exactly one checker invocation in cut {n}")
            block=block.replace("(by decide +kernel)",f"chunkCheck{n}")
        body.append(block)
    seeds = re.search(r"(?m)^def eightSeeds : List Nat := \[[^]]*\]", stand)[0]
    body += [seeds, """
theorem eightRedImpossible {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f)
    (hi : initial.OK f) : ¬ ∀ x ∈ eightSeeds, f x = true := by
  intro hr
  have hs := assume_ok hn hi eightSeeds hr
  have e : same (assumeRed eightSeeds) s220 = true := by decide +kernel
  exact p220 hn hp ((same_eq e) ▸ hs)
end GreenHitting
#print axioms GreenHitting.p220
#print axioms GreenHitting.eightRedImpossible
"""]
    (out/"GreenEight.lean").write_text("".join(body))
    return modules

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("source",type=Path)
    p.add_argument("out",type=Path)
    p.add_argument("archives",nargs="*",type=Path)
    p.add_argument("--sources-only",action="store_true")
    args=p.parse_args()
    raw=args.source.read_bytes()
    if sha(raw)!=STAND_SHA:
        raise ValueError("Archived candidate SHA-256 differs")
    out=args.out
    out.mkdir(parents=True,exist_ok=True)
    modules=write_link_source(raw.decode(),out)
    if args.sources_only:
        return
    accepted={}
    record=[]
    expected={"PureCut","GreenStates",*modules}
    for archive in args.archives:
        digest=sha(archive.read_bytes())
        with zipfile.ZipFile(archive) as z:
            byname={Path(x).name:x for x in z.namelist() if not x.endswith("/")}
            for name in expected:
                key=name+".receipt.json"
                if key not in byname:
                    continue
                rec=json.loads(z.read(byname[key]))
                if not rec["verified"] or rec["exit"]!=0:
                    continue
                obj=z.read(byname[name+".olean"]); src=z.read(byname[name+".lean"])
                if sha(src)!=rec["source_sha256"] or sha(obj)!=rec["object_sha256"] or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in rec["lean_version"]:
                    raise ValueError("Invalid archived receipt for "+name)
                if sha(z.read(byname[name+".log"]))!=rec["stdout_sha256"]:
                    raise ValueError("Compiler log digest mismatch for "+name)
                for group in re.findall(r"depends on axioms:\s*\[([^]]*)\]",rec["stdout"]):
                    if {v.strip() for v in group.split(",") if v.strip()}-ALLOWED:
                        raise ValueError("Unexpected axiom for "+name)
                if name.startswith("GreenChunk"):
                    case=int(name.removeprefix("GreenChunk"))
                    theorem=f"GreenHitting.chunkCheck{case}"
                    if theorem not in rec["named_theorems"] or theorem not in rec["stdout"]:
                        raise ValueError(f"Missing numerical theorem {theorem}")
                old=accepted.get(name)
                if old is not None and old!=rec["object_sha256"]:
                    raise ValueError("Nondeterministic shared object "+name)
                accepted[name]=rec["object_sha256"];(out/(name+".olean")).write_bytes(obj)
                record.append({"module":name,"archive":archive.name,"archive_sha256":digest,"source_sha256":sha(src),"object_sha256":sha(obj)})
    missing=sorted(expected-accepted.keys())
    if missing:
        raise ValueError("Missing compiled modules: "+", ".join(missing))
    (out/"input-object-receipt.json").write_text(json.dumps(record,indent=2)+"\n")
if __name__=="__main__":
    main()
