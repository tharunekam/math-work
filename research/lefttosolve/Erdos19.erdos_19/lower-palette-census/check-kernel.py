"""Compile each lower-rank interval and its stronger twelve-color transfer theorem."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys

HARNESS = Path(__file__).resolve().parent
ROOT = "research/lefttosolve/Erdos19.erdos_19"
VERIFY = Path("checker") / ROOT / "complete-palette-verification/complete-palette.py"
compile_module = runpy.run_path(str(VERIFY))["compile_module"]
KERNEL = Path(os.environ["KERNEL"]).resolve()

def sha(path):
    return sha256(path.read_bytes()).hexdigest()

def prepare(inputs):
    inputs.mkdir(exist_ok=True)
    deps = inputs / "deps"
    deps.mkdir()
    worker = Path("worker/research/math-fleet/workers/w9061618/research")
    modules = ["E19Packed", "E19FastPacked", "E19PaletteDecision", "E19PaletteJoin", "E19LowerPaletteJoin"]
    receipt = []
    for name in modules:
        src = HARNESS if name == "E19LowerPaletteJoin" else worker
        shutil.copyfile(src/(name+".lean"), deps/(name+".lean"))
        receipt.append(compile_module(KERNEL,deps,deps,name))
    (deps/"dependency-audits.json").write_text(json.dumps(receipt,indent=2)+"\n")
    for name in ["make-palette-pages.py","check-palette-pages.py","join-palette-pages.py"]:
        shutil.copyfile(worker/name,inputs/name)
    subprocess.run(["node", "--max-old-space-size=4480", str(HARNESS/"collect-original.mjs"),
                    str(worker/"w632-original-enumerate.mjs"), str(inputs)], check=True)
    restored = Path("restored-corpus")
    subprocess.run([sys.executable,str(HARNESS/"restore-original.py"),str(restored),"--compare",str(inputs)],check=True)
    ten = Path("packet") / ROOT / "ten-line-census"
    subprocess.run([sys.executable,str(HARNESS/"verify-original.py"),str(inputs),str(ten)],check=True)
    (inputs/"rank-ten-parents.gz").unlink()
    report = {"checked_commit":os.environ["GITHUB_SHA"],
              "input_commit":"85bd415955218ddb32cb239b6564db29f03a4f6e",
              "rank_ten_parents_commit":"c93507485d0b276bdba9605f4094c92578363fc0",
              "verifier_commit":"80894aaf05408c113f102beb9e2916c0d7beb0e0",
              "compiler":subprocess.check_output([str(KERNEL),"--version"],text=True).strip(),
              "six_through_nine_models":272764,"verified_twelve_color_assignments":58806}
    (inputs/"provenance.json").write_text(json.dumps(report,indent=2)+"\n")

def verify(inputs, stage, rank):
    data = inputs/("rank-"+str(rank))
    name = "E19LowerRank" + str(rank)
    generator = inputs/"make-palette-pages.py"
    subprocess.run([sys.executable,str(generator),str(data/"models.ndjson"),str(data/"palette-witnesses.bin"),
                    str(data/"models.txt"),str(data/"codes.txt"),str(stage),"--page-size","128",
                    "--name",name+"Page"],check=True)
    spec = stage/"palette-pages.json"
    pages = json.loads(spec.read_bytes())
    count = 0
    row_re = re.compile(r"^  \(\[([0-9,]+)\],\.(?:smaller|five [0-9]+|table \d+)\),?$")
    with (data/"models.ndjson").open("rb") as originals:
        for page in pages:
            source = stage/(page["module"]+".lean")
            text = source.read_text()
            assert sha(source) == page["source_sha256"]
            changes = [("import E19PaletteDecision", "import E19LowerPaletteJoin"),
                ("private theorem colors :", "private theorem twelve : bank.all (E19Packed.good 12) = true :=\n"
                    "  E19Packed.Fast.all_good 12 bank (by decide +kernel)\nprivate theorem colors :"),
                ("theorem covers : ∀ p ∈ page, Covered p.1 := cover_page colors records",
                 "theorem covers : ∀ p ∈ page, E19LowerPaletteJoin.TwelveCovered p.1 :=\n"
                 "  E19LowerPaletteJoin.page_covered twelve colors records")]
            for old,new in changes:
                assert text.count(old) == 1, old
                text = text.replace(old,new)
            assert count == page["first"]
            for line in text.splitlines():
                match = row_re.fullmatch(line)
                if match:
                    assert list(map(int,match[1].split(","))) == json.loads(next(originals))
                    count += 1
            assert count == page["first"] + page["records"]
            source.write_text(text)
            page["source_sha256"] = sha(source)
        assert not originals.read(1)
    spec.write_text(json.dumps(pages,indent=2)+"\n")
    identity = json.loads((data/"summary.json").read_bytes())
    assert count == identity["models"]
    deps = inputs/"deps"
    subprocess.run([sys.executable,str(inputs/"check-palette-pages.py"),str(KERNEL),str(stage),str(deps)],check=True)
    old = (inputs/"join-palette-pages.py").read_text()
    assert old.count("E19PaletteJoin") >= 2
    joiner = stage/"join-strong-palettes.py"
    joiner.write_text(old.replace("E19PaletteJoin","E19LowerPaletteJoin"))
    joined = name+"AllTwelve"
    subprocess.run([sys.executable,str(joiner),str(KERNEL),str(stage),str(deps),joined],check=True)
    assert json.loads((stage/"palette-join.json").read_bytes())["records"] == count
    lines = ["import "+joined,"","namespace "+name,"abbrev models := "+joined+".models",
             "theorem twelve : E19LowerPaletteJoin.CoveredList models := "+joined+".covers",
             "theorem covers : E19PaletteJoin.CoveredList models := E19LowerPaletteJoin.forgetList twelve",
             "end "+name,"#print axioms "+name+".twelve","#print axioms "+name+".covers",""]
    (stage/(name+".lean")).write_text("\n".join(lines))
    result = compile_module(KERNEL,stage,deps,name)
    result.update({"original":identity,"provenance":json.loads((inputs/"provenance.json").read_bytes())})
    (stage/"complete-receipt.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode",choices=("prepare","rank"))
    parser.add_argument("--inputs",type=Path,default=Path("inputs"))
    parser.add_argument("--stage",type=Path,default=Path("pages"))
    parser.add_argument("--rank",type=int,choices=(6,7,8,9))
    args = parser.parse_args()
    assert not sys.flags.optimize
    if args.mode == "prepare":
        prepare(args.inputs)
    else:
        verify(args.inputs,args.stage,args.rank)
