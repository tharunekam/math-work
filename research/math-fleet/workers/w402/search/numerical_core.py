"""Extract the exact executable checker definitions for a stock Lean-only numerical replay."""
import argparse
from pathlib import Path
import re

DECLARATIONS = {
    "NamedSearch": ["abbrev EdgeList","def name","def required"],
    "RowCertificate": ["def edgeBit","def closed","inductive Outcome","structure SearchRow",
                       "def checkedCopy","def actionValid","def SearchRow.action"],
    "Shortcuts": ["def followsTo","def shortcutOK"],
    "GuardedRows": ["def guardedRowValid"],
    "ExactGuards": ["inductive MetricWitness","def crowdOK","def metricOK"],
    "GeodesicSeed": ["def pathLabel","def namedPathEdges"],
    "MarkedRing": ["def ringPositionName","def ringEdges","def admissibleRing","instance",
                   "inductive RingWitness","def ringRow","def ringOK"],
    "PackedRows": ["def belowMask","def triangularIndex","def unpackEdges","def unpackImages","def unpackPath"],
    "PackedRing": ["def base64Digit","def readWord","def leadingZeroBits","def variableField",
                   "def decodeRingNames","def crowdedAt","def decodeRingAction","def decodeRingActions",
                   "def decodeRingCell"],
    "LocalDegree": ["def fullNeighborOK","inductive LocalWitness","def localOK"],
    "PackedLocal": ["def decodeLocalAction","def decodeLocalActions","def decodeLocalCell"],
}


def declarations(source):
    lines = source.splitlines()
    for i,line in enumerate(lines):
        if not re.match(r"^(?:def|abbrev|theorem|structure|inductive|instance)\b",line):
            continue
        j = i+1
        while j < len(lines) and (lines[j].startswith(" ") or not lines[j]):
            j += 1
        yield line, "\n".join(lines[i:j]).rstrip()


def extract(inputs, output):
    output.mkdir(parents=True,exist_ok=True)
    items = ["import Mathlib.Data.List.Chain", "import Mathlib.Data.List.Rotate", "", 'local notation "ℕ" => Nat', "", "namespace W402", ""]
    for name, keys in DECLARATIONS.items():
        ds = list(declarations((inputs/(name+".lean")).read_text()))
        for key in keys:
            matches = [block for head,block in ds if re.match(re.escape(key)+r"(?:\s|$)",head)]
            if len(matches)!=1:
                raise ValueError(f"{name}: expected exactly one {key}, found {len(matches)}")
            items += [matches[0], ""]
    path = output/"W402NumericalCore.lean"
    path.write_text("\n".join(items+["end W402",""]))
    src=(inputs/"LocalDistance9.lean").read_text()
    header,found,_=src.partition("private theorem join ")
    if not found:
        raise ValueError("expected the finite arithmetic join")
    header=header.replace("import PackedLocal", 'import W402NumericalCore\n\nlocal notation "ℕ" => Nat')
    header=header.replace("open SimpleGraph\n","").replace("private def db","def db").replace("private def guard","def guard")
    (output/"W402NearNineData.lean").write_text(header+"\nend W402.LocalDistance9\n")
    rows=251
    width=4
    names=[]
    for index,lo in enumerate(range(0,rows,width)):
        name=f"W402NearNine{index:03d}"
        names.append(name)
        length=min(width,rows-lo)
        body=f"""import W402NearNineData

local notation "ℕ" => Nat

namespace W402.LocalDistance9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows{index:03d} : ∀ j : Fin {length}, guardedRowValid db guard 21 ({lo}+j.val) = true := by
  decide +kernel

#print axioms rows{index:03d}

end W402.LocalDistance9
"""
        (output/(name+".lean")).write_text(body)
    from render_blocks import JOIN
    assembled = ["import "+name for name in names]
    assembled += ["", 'local notation "ℕ" => Nat', "", "namespace W402.LocalDistance9", "", JOIN, ""]
    def combine(lo,hi):
        if hi == lo+1:
            return f"rows{lo:03d}"
        mid = (lo+hi)//2
        first,second = combine(lo,mid),combine(mid,hi)
        start,split,end = width*lo,min(rows,width*mid),min(rows,width*hi)
        name = f"range{start}to{end}"
        assembled.extend([f"private theorem {name} : ∀ j : Fin {end-start}, guardedRowValid db guard 21 ({start}+j.val) = true :=",
                          f"  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := {start})",
                          f"    (left := {split-start}) (right := {end-split}) {first} {second}", ""])
        return name
    allrows = combine(0,len(names))
    root = re.search(r"local_search_conclude .*?\(root := (\d+)\)",src).group(1)
    labels = re.search(r"near db witness (\[[^\]]+\])",src).group(1)
    assembled += ["theorem every_checked_row (i : Fin 251) : guardedRowValid db guard 21 i = true := by",
                  f"  simpa using {allrows} i", "", "set_option maxRecDepth 100000 in",
                  "set_option maxHeartbeats 0 in",
                  f"theorem initial_row_fits : checkedCopy 10 (namedPathEdges 9) (db {root}) {labels} = true := by",
                  "  decide +kernel", "", "#print axioms every_checked_row", "#print axioms initial_row_fits",
                  "", "end W402.LocalDistance9", ""]
    (output/"W402NearNineAll.lean").write_text("\n".join(assembled))
    (output/"modules.txt").write_text("\n".join(["W402NumericalCore","W402NearNineData",*names,"W402NearNineAll"])+"\n")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs",type=Path)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    extract(args.inputs,args.output)
