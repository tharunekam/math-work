"""Independently check the exact 3407 numerical declarations in bounded Lean processes."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

PROOF = "e54dc40e01772e1edfdbfa436e1c752852a2f81d8b980706009fcc0801a9a27d"
KERNEL = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
IMPORTS = ["Init.Data.Nat.Sqrt", "Init.Data.Nat.Bitwise", "Init.Data.List.TakeDrop",
           "Init.Data.List.Range", "Init.Data.List.Lemmas", "Init.Data.Nat.Mod",
           "Init.Data.Bool", "Init.Data.List.Nat.Range"]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def setup(source, work):
    raw = source.read_bytes()
    assert digest(raw) == PROOF
    code = raw.decode("utf-8")
    a = code.index("namespace A059958Core")
    b = code.index("end A059958Core", a) + len("end A059958Core")
    c = code.index("namespace A059958Residues", b)
    d = code.index("namespace A059958Partitions", c)
    prefix = code[a:b] + "\n\n" + code[c:d]
    def put(name, imports, body):
        (work / (name + ".lean")).write_text("prelude\n" + "".join("import "+x+"\n" for x in imports)
                                              + "\n" + body.rstrip() + "\n", encoding="utf-8", newline="\n")
    put("A059958NumericCore", IMPORTS, prefix)
    original = {int(n): line for line in code[d:].splitlines()
                if (match := re.fullmatch(r"theorem c(\d+) : .+", line)) for n in [match.group(1)]}
    assert list(original) == list(range(3407))
    leaves = [i for i, line in original.items() if line.endswith(" := by decide +kernel")]
    leaf_indices = set(leaves)
    joins = [i for i in original if i not in leaf_indices]
    assert (len(leaves),len(joins)) == (1704,1703)
    owners, leaf_modules, join_modules = {}, [], []
    for numbers, width, label, modules in [(leaves,12,"Leaf",leaf_modules),(joins,80,"Join",join_modules)]:
        for first in range(0,len(numbers),width):
            block = numbers[first:first+width]
            mod = "A059958" + label + format(first//width,"03d")
            imports = {"A059958NumericCore"}
            for i in block:
                for child in map(int,re.findall(r"\bc(\d+)\b",original[i].split(" := ",1)[1])):
                    if child not in block:
                        imports.add(owners[child])
                owners[i] = mod
            put(mod,sorted(imports),"namespace A059958Partitions\n\n" +
                "\n".join(original[i] for i in block)+"\n\nend A059958Partitions")
            modules.append(mod)
    end = code.index("end A059958Partitions", d)
    terminal = code[code.index("theorem complete :",d):end].strip()
    assert terminal.endswith("A059958ModularSearch.sound _ _ _ _ c3406")
    put("A059958NumericComplete",[owners[3406]],
        "namespace A059958Partitions\n\n"+terminal+"\n\nend A059958Partitions\n\n"+
        "#print axioms A059958Partitions.complete")
    return leaf_modules, join_modules


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("proof",type=Path)
    cli.add_argument("work",type=Path)
    cli.add_argument("--jobs",type=int,default=3)
    cli.add_argument("--lean",default="lean")
    args = cli.parse_args()
    w = args.work.resolve()
    w.mkdir(parents=True,exist_ok=True)
    version = subprocess.check_output([args.lean,"--version"],text=True).strip()
    assert KERNEL in version
    leaves, joins = setup(args.proof,w)
    env = dict(os.environ,LEAN_PATH=str(w),LEAN_NUM_THREADS="1",MALLOC_ARENA_MAX="2")
    def check(mod):
        cmd = [args.lean,"-j1","-M2000","-DwarningAsError=true","-o",mod+".olean",mod+".lean"]
        start = time.monotonic()
        p = subprocess.run(cmd,cwd=w,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        result = {"module":mod,"source_sha256":digest((w/(mod+".lean")).read_bytes()),
                  "command":cmd,"exit":p.returncode,"seconds":round(time.monotonic()-start,3),
                  "stdout":p.stdout.decode("utf-8",errors="replace"),"lean":version}
        (w/(mod+".log")).write_bytes(p.stdout)
        if p.returncode == 0:
            result["olean_sha256"] = digest((w/(mod+".olean")).read_bytes())
        (w/(mod+".json")).write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
        if p.returncode:
            print(mod,p.returncode,result["stdout"],flush=True)
            raise RuntimeError(mod)
        return result
    records = [check("A059958NumericCore")]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        futures = [pool.submit(check,m) for m in leaves]
        for num, future in enumerate(as_completed(futures),1):
            records.append(future.result())
            if num % 10 == 0 or num == len(leaves):
                print("completed leaf modules",num,"of",len(leaves),flush=True)
    for mod in joins + ["A059958NumericComplete"]:
        records.append(check(mod))
    last = records[-1]["stdout"]
    allowed = {"propext","Classical.choice","Quot.sound"}
    assert "A059958Partitions.complete" in last and "sorryAx" not in last
    if "does not depend on any axioms" not in last:
        report = re.search(r"depends on axioms: \[([^]]*)\]",last)
        assert report and {s.strip() for s in report[1].split(",")} <= allowed, last
    finished = {"exact_source":PROOF,"kernel":version,"numerical_declarations":3407,
                "leaves":1704,"joins":1703,"module_count":len(records),
                "terminal":"A059958Partitions.complete","terminal_log":last,
                "scope":"Exact finite numerical search. The private upstream transport and OMA.solution are checked separately by the stock checker.",
                "records":sorted(records,key=lambda r:r["module"])}
    (w/"complete.json").write_text(json.dumps(finished,indent=2)+"\n",encoding="utf-8")
    print(last,flush=True)


if __name__ == "__main__":
    main()
