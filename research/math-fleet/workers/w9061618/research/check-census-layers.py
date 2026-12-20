"""Replay every finite parent and stitch each layer to its actual predecessor."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json
import os
import re
import shlex
import subprocess
import sys

parser = ArgumentParser(description=__doc__)
parser.add_argument("kernel", type=Path)
parser.add_argument("evidence", type=Path)
parser.add_argument("--depth", type=int, choices=range(1, 7), default=4)
args = parser.parse_args()
kernel = args.kernel.resolve()
out = args.evidence.resolve()
sources = Path(__file__).resolve().parent
subprocess.run([sys.executable, str(sources/"make-census-edges.py"),
                str(sources/"w632-original-enumerate.mjs"), str(out), str(args.depth)], check=True)
counts = [(1,3,3), (3,12,12), (12,56,75), (56,223,418), (223,1034,2466), (1034,4823,12568)]
allowed = {"propext", "Classical.choice", "Quot.sound"}


def check(module, declarations):
    arguments = [str(kernel), "-j1", "-DwarningAsError=true", "-DElab.async=false",
                 "--json", "-o", module+".olean", module+".lean"]
    (out/(module+".command")).write_text("LEAN_PATH=. "+shlex.join(arguments)+"\n")
    with (out/(module+".stdout")).open("wb") as stdout, (out/(module+".stderr")).open("wb") as stderr:
        result = subprocess.run(arguments, env={**os.environ, "LEAN_PATH":"."}, cwd=out,
                                stdout=stdout, stderr=stderr)
    (out/(module+".exit")).write_text(str(result.returncode)+"\n")
    if result.returncode:
        for suffix in [".stdout", ".stderr"]:
            print((out/(module+suffix)).read_text()[:3000], file=sys.stderr)
        raise RuntimeError(f"{module} exited {result.returncode}")
    messages = [json.loads(line) for line in (out/(module+".stdout")).read_text().splitlines()]
    assert all(row["severity"]=="information" for row in messages), module
    assert not (out/(module+".stderr")).read_bytes(), module
    assert len(messages)==len(declarations), (module,len(messages),declarations)
    audits = {}
    for expected in declarations:
        matching = [row["data"] for row in messages if f"'{expected}'" in row["data"]]
        assert len(matching)==1, (expected,messages)
        text = matching[0]
        match = re.search(r"depends on axioms: \[([^\]]*)\]", text)
        if "does not depend on any axioms" in text:
            axioms = []
        else:
            assert match, text
            axioms = match[1].split(", ")
            assert set(axioms)<=allowed, text
        audits[expected] = axioms
    return {"module":module,"source_sha256":sha256((out/(module+".lean")).read_bytes()).hexdigest(),
            "axioms":audits,"exit":0}


for depth in range(1, args.depth+1):
    data = json.loads((out/f"rank-{depth}.json").read_bytes())
    parents = data["parents"]
    observed = (len(parents),len(data["models"]),sum(len(edges) for parent,edges in parents))
    assert observed == counts[depth-1], observed
    mod = f"E19CensusDepth{depth}"
    records = [check(mod+"Models", [])]
    for i in range(len(parents)):
        records.append(check(mod+f"Parent{i}", [mod+f".parent{i}"]))
    records.append(check(mod, [mod+".source_rows",mod+".allChecked",mod+".layer_covers"]))
    (out/(mod+"-receipt.json")).write_text(json.dumps({
        "parents":observed[0],"representatives":observed[1],"edges":observed[2],
        "checks":records},indent=2)+"\n")
    print(f"Depth {depth}: {observed} verified in {len(records)} modules", flush=True)

if (out/"E19CensusInduction.olean").exists():
    entries = []
    for depth in range(1, args.depth+1):
        name = f"E19CensusDepth{depth}"
        entries.append(check(name+"Entries", [name+".regular_sources",name+".entry"]))
    name = f"E19CensusFirst{args.depth}"
    entries.append(check(name, [name+".covers"]))
    (out/(name+"-receipt.json")).write_text(json.dumps(entries,indent=2)+"\n")
else:
    raise RuntimeError("numerical layer checks finished, missing structural induction object")
