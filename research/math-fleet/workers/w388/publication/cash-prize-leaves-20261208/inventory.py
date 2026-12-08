import collections
import json
import pathlib
import re
import subprocess
import sys

PRIZES = set([142,20,30,64,592,1191,687,1135,28,19,39,40,41,500,564,601,66,712,89,107,161,713,52,165,114,128,77,50,595,78,86,104,120,241,99,101,1029,159,588,132,708,552,32,661,7,647,634,1052,470])
PREFIX = re.compile(r"^(?:Erdos|erdos[-_]?)([0-9]+)", re.I)
DEFS = re.compile(r"(?m)^(?:(?:private|noncomputable|protected) +)*(?:def|abbrev) +(H[0-9]+) *: *Prop *:=")
END = re.compile(r"(?m)^(?:/--|/-!|(?:private |noncomputable |protected )*(?:def|abbrev|lemma|theorem|end)\b)")
repo = pathlib.Path(sys.argv[1])
out = pathlib.Path(sys.argv[2])
out.mkdir(parents=True, exist_ok=True)

def git(*args, stdin=None):
    return subprocess.check_output(["git", "-C", str(repo), *args], input=stdin)

head = git("rev-parse","HEAD").decode().strip()
def ids_in(directory):
    rows = git("ls-tree", "HEAD:"+directory).decode().splitlines()
    return {name[:-5]: pieces.split()[2] for pieces,name in (r.split("\t",1) for r in rows) if name.endswith(".lean")}

proofs, reducers = ids_in("proofs"), ids_in("reductions")
keys = sorted(id for id in reducers if (m:=PREFIX.match(id)) and int(m[1]) in PRIZES)
# Feed one explicit pathspec file to checkout-index after a non-sparse index read.
paths = [("reductions/"+k+".lean").encode() for k in keys]
git("checkout-index","-z","--stdin",stdin=b"\0".join(paths)+b"\0")
counts = collections.Counter()
rows = []
for key in keys:
    source = (repo/"reductions"/(key+".lean")).read_text(encoding="utf8")
    for m in DEFS.finditer(source):
        child = key+"."+m[1]
        root = int(PREFIX.match(key)[1])
        counts[(root,"children")]+=1
        if child in proofs:
            counts[(root,"present")]+=1
            continue
        if any(child+".R"+str(i) in reducers for i in range(1,31)):
            counts[(root,"reduced")]+=1
            continue
        tail = source[m.end():]
        end = END.search(tail)
        prop = " ".join(tail[:end.start() if end else len(tail)].split())
        score = int(bool(re.search(r"Fin\s+(?:[1-9][0-9]*)",prop)))*2
        score += int(bool(re.search(r"[≤<]\s*(?:[3-9]|[1-9][0-9]+)\b",prop)))
        score += int(bool(re.search(r"\b(?:IsPrimePower|decide|ZMod|Bool|choose|Finset\.range|Finset\.Icc|omega|norm_num)\b",prop)))
        score -= 2*int(any(w in prop for w in ["atTop","∀ᶠ","Filter","Tendsto","infinite","Infinite"]))
        doc = source[:m.start()].rstrip()
        ld = doc.rfind("/--")
        doc = " ".join(doc[ld+3:-2].split()) if ld>=0 and doc.endswith("-/") else ""
        rows.append({"id":child,"parent":reducers[key],"root":root,"score":score,"prop":prop,"doc":doc})
        counts[(root,"unfilled")]+=1
rows.sort(key=lambda a:(-a["score"],len(a["prop"]),a["id"]))
(out/"unfilled.json").write_text(json.dumps({"head":head,"roots":sorted(PRIZES),"proofNames":len(proofs),"reductionNames":len(reducers),"selectedReducers":len(keys),"registeredUnfilled":rows},ensure_ascii=False,indent=2)+"\n")
print("OFFICIAL_HEAD",head,"NUMBER_OF_REDUCERS",len(keys),"UNFILLED",len(rows))
print("COUNTS",json.dumps({r:{k:counts[r,k] for k in ("children","present","reduced","unfilled")} for r in sorted(PRIZES)},sort_keys=True))
for s in sorted(PRIZES):
    print("ROOT",s)
    for a in [a for a in rows if a["root"]==s][:7]:
        print("CANDIDATE",a["id"],a["score"],a["doc"][:150],a["prop"][:420])
