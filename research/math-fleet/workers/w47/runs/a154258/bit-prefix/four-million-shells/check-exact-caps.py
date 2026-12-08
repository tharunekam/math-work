from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import hashlib, json, os, re, shutil, subprocess, sys

proof=Path("proof").resolve()
formal=Path("formal").resolve()
out=Path("result").resolve()
out.mkdir(exist_ok=True)
def read_cmd(path, args):
    return subprocess.check_output(args, cwd=path, text=True, stderr=subprocess.STDOUT).strip()
pin=os.environ["SOURCE_PIN"]
assert read_cmd(proof,["git","rev-parse","HEAD"])==pin
assert read_cmd(formal,["git","rev-parse","HEAD"])=="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
assert read_cmd(formal/".lake/packages/mathlib",["git","rev-parse","HEAD"])=="0df444a360eaa60ab8c11dca51a86af692955474"
version=read_cmd(formal,["lean","--version"])
root=proof/"research/math-fleet/workers/w47/runs/a154258/bit-prefix/"
targets=["ExactCappedPrime2000000Rank1","ExactCappedPrime2000000Rank2","ExactCappedPrime2000000Rank3","ExactCappedPrime4004000Rank1","ExactCappedPrime4004000Rank2","ExactCappedPrime4004000Rank3","ExactCappedBasis2063080Rank1","ExactCappedBasis2060914Rank2","ExactCappedBasis2028970Rank3","ExactCappedBasis4155484Rank1","ExactCappedBasis4082057Rank2","ExactCappedBasis4035577Rank3"]
sources={p.stem:p for folder in [root,root/"four-million-shells",root/"four-million-shells"/"sharp-extrema"] for p in folder.glob("*.lean")}
deps={}
def discover(name):
    if name in deps:
        return
    s=sources[name].read_text()
    imports=[n for row in re.findall(r"^(?:(?:public|private|meta) )*import (.+)$",s,re.M) for n in row.split() if n in sources]
    deps[name]=set(imports)
    for n in imports: discover(n)
for n in targets: discover(n)
olean=formal/".lake/build/lib/lean"
olean.mkdir(parents=True,exist_ok=True)
for n in deps: shutil.copyfile(sources[n],formal/(n+".lean"))
required={"FourMExact":["A154258.Bits.Cert4004000.Basis.exact_four_million_shells"],
          "FourMThreeOriginals":["A154258.Bits.Cert4004000.Basis.three_original_primes","A154258.Bits.Cert4004000.Basis.original_after_two_deletions"],
          "MultiplicityKernel":["A154258.Bits.Multiplicity.marks_spec","A154258.Bits.Multiplicity.witness_of_specific_shift","A154258.Bits.Multiplicity.three_of_certificate"]}
for mod in targets:
    thm = "least_uniform_budget" if "CappedPrime" in mod else "last_covered_prefix"
    required[mod] = ["A154258.Bits.Cert4004000.Basis."+mod+"."+thm]
def compile_one(n):
    content=sources[n].read_bytes()
    assert not re.search(rb"\b(sorry|admit|axiom|native_decide)\b",content),n
    command=["lake","env","lean","-DwarningAsError=true","-o",str(olean/(n+".olean")),n+".lean"]
    r=subprocess.run(command,cwd=formal,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    audit={}
    if r.returncode==0:
        for name in required.get(n,[]):
            pat=r"'"+re.escape(name)+r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
            hits=list(re.finditer(pat,r.stdout,re.S))
            if len(hits)!=1: raise ValueError((name,"missing unique axiom output",r.stdout))
            body=hits[0].group(1) or ""
            used={t.strip() for t in body.split(",") if t.strip()}
            if not used<={"propext","Classical.choice","Quot.sound"}: raise ValueError((n,used))
            audit[name]=sorted(used)
    rec={"module":n,"source":pin,"sha256":hashlib.sha256(content).hexdigest(),"command":command,"exit":r.returncode,"stdout":r.stdout,"axioms":audit}
    (out/(n+".json")).write_text(json.dumps(rec,indent=2))
    print(n,r.returncode,r.stdout,flush=True)
    return r.returncode==0
pending=set(deps)
results={}
futures={}
with ThreadPoolExecutor(max_workers=2) as pool:
    while pending or futures:
        for n in sorted(pending):
            if not deps[n]<=results.keys(): continue
            if any(not results[v] for v in deps[n]):
                pending.remove(n)
                results[n]=False
                continue
            if len(futures)==2: break
            pending.remove(n)
            futures[pool.submit(compile_one,n)]=n
        if futures:
            done,_=wait(futures,return_when=FIRST_COMPLETED)
            for f in done:
                n=futures.pop(f)
                try: results[n]=f.result()
                except Exception as exc:
                    print(n,"receipt failure",repr(exc),flush=True)
                    results[n]=False
        elif pending and not any(deps[n]<=results.keys() for n in pending):
            raise RuntimeError("cyclic dependencies")
summary={"source":pin,"lean":version,"compiled":sum(results.values()),"module_count":len(deps),"endpoints":{n:results.get(n) for n in targets},"failed_or_blocked":sorted(n for n in results if not results[n])}
(out/"summary.json").write_text(json.dumps(summary,indent=2))
print(json.dumps(summary),flush=True)
sys.exit(0 if all(results.values()) else 1)
