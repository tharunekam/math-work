"""Emit the compact Lean source for the complete W114 global 47 witness."""
import argparse
import base64
from collections import Counter
import json
from pathlib import Path
import re

PREFIX = "MathFleet.W114."
SENTINEL = "endIndex"


def natural(x):
    value = int(x)
    if value < 0 or str(value) != str(x):
        raise ValueError(f"invalid natural number: {x}")
    return str(value)


def array(xs):
    return "[" + ",".join(map(natural, xs)) + "]"


def pos(cursor):
    values = [natural(cursor[k]) for k in ("bit", "byte", "index")]
    values.append(SENTINEL if cursor["next"] == -1 else natural(cursor["next"]))
    return "⟨" + ",".join(values) + "⟩"


def packet_source(packet):
    h = packet["header"]
    assert h["format"] == "W114-W47-POLICY-1"
    cut = base64.b64decode(packet["cut"], validate=True)
    sparse = base64.b64decode(packet["sparse"], validate=True)
    assert len(cut)*8 >= h["bit_length"] > (len(cut)-1)*8 and len(h["books"]) == 3
    books = ["⟨" + array(b["counts"]) + ",#" + array(b["symbols"]) + "⟩" for b in h["books"]]
    return """import MathFleet.W114.Stream47

/-! Shared compact cutoff and price data for the 47 branch of TheBarLab's 43-case reduction. -/

namespace MathFleet.W114.Branch47Data

open MathFleet.W114.Stream47

def packet : Packet :=
  ⟨""" + '","'.join(['"'+packet["cut"],packet["sparse"]+'"']) + "," + str(len(sparse)) + "," + ",\n   ".join(books) + "⟩\n\nend MathFleet.W114.Branch47Data\n"


HEADER = """import MathFleet.W114.Forest47
import MathFleet.W114.Branch47Data

/-! Topologically ordered local derivations for the 369516-state 47 branch. -/

namespace MathFleet.W114.Branch47Upper

open MathFleet.W114.Forest47 MathFleet.W114.Stream47 MathFleet.W114.ZeroThree
open MathFleet.W114.Branch47Data

private def factors : Array ℕ := #FACTOR_DICTIONARY

private def resolve (ids : List ℕ) : List ℕ :=
  ids.map fun i => (factors[i]?).getD 0

private def node (l c e : ℕ) (ids : List ℕ) : Node :=
  let xs := resolve ids
  ⟨l, xs.foldl max 0, c, 2^e, xs⟩

private def zeroState (l e : ℕ) (ids : List ℕ) : State :=
  let s := node l 0 e ids
  (s.level, s.lower, s.scale, s.factors)

private def z (l e : ℕ) (ids : List ℕ) (zs : List ZeroCut) (prior : ℕ) (p q : Position)
    (pass : (runZero (zeroState l e ids) zs packet prior p).1 = true := by
      set_option maxRecDepth 32768 in
        set_option maxHeartbeats 10000000 in decide +kernel) : ZeroCut :=
  ⟨⟨_, verifyZeroChunk _ zs packet prior p pass⟩, q⟩

private def m (l c e : ℕ) (ids : List ℕ) (zs : List ZeroCut) (ps : List PositiveCut)
    (prior : ℕ) (p q : Position)
    (pass : (runMixed zs ps packet l (node l c e ids).lower c (2^e) (resolve ids) prior p).1 = true := by
      set_option maxRecDepth 32768 in
        set_option maxHeartbeats 10000000 in decide +kernel) : PositiveCut :=
  ⟨node l c e ids, verifyMixedChunk _ zs ps packet prior p pass, q⟩

"""


def emit(cuts, roots, final=False):
    assert cuts["visited"] == 369516 and cuts["root"] == len(cuts["chunks"])-1
    entries = cuts["chunks"]
    assert [r["id"] for r in entries] == list(range(len(entries)))
    assert sum(r["own_rows"] for r in entries) == cuts["visited"]
    selected = set()
    def visit(i):
        if i in selected:
            return
        r = entries[i]
        for d in r["deps"]:
            assert 0 <= d < i
            visit(d)
        selected.add(i)
    for i in roots:
        visit(i)
    global_factors=Counter(int(f) for row in entries for f in row["native_xs"])
    factors=sorted(global_factors,key=lambda f:(-global_factors[f],f))
    lookup={f:i for i,f in enumerate(factors)}
    lines = [HEADER.replace("FACTOR_DICTIONARY",array(factors))]
    for i in sorted(selected):
        r = entries[i]
        s = r["state"]
        positive = int(s["c"]) > 0
        D = int(s["D"])
        assert D>0 and D & (D-1)==0
        xs = r["native_xs"]
        assert sorted(map(int,xs))==sorted(map(int,s["X"]))
        assert max(map(int,xs))==int(s["b"])
        args=[natural(s["level"])]
        if positive:
            args.append(natural(s["c"]))
        args += [str(D.bit_length()-1),array(lookup[int(f)] for f in xs)]
        def refs(positive):
            return "[" + ",".join("v"+str(d) for d in r["deps"] if (int(entries[d]["state"]["c"])>0)==positive) + "]"
        parts = ["m" if positive else "z",*args,refs(False)]
        if positive:
            parts.append(refs(True))
        else:
            assert refs(True)=="[]"
        prior = 0 if r["parentZ"] is None else r["parentZ"]
        parts += [natural(prior),pos(r["begin"]),pos(r["end"])]
        lines.append("private def v"+str(i)+" := "+" ".join(parts)+"\n")
    if not final:
        for i in sorted(set(roots)):
            if int(entries[i]["state"]["c"])>0:
                lines.append("theorem benchmark_"+str(i)+" : Goal v"+str(i)+".root := v"+str(i)+".proof\n")
            else:
                lines.append("theorem benchmark_"+str(i)+" : StateValid v"+str(i)+".certified.state := v"+str(i)+".certified.proof\n")
    if final:
        i=cuts["root"]
        assert sorted(selected)==list(range(len(entries)))
        assert entries[i]["native_xs"]==[13,19,31,43,47]
        lines.append("\ntheorem closed_45_47_1_268435456_13_19_31_43_47 :\n")
        lines.append("    MathFleet.W114.Derives 45 47 1 268435456 {13,19,31,43,47} := by\n")
        lines.append("  have h := v"+str(i)+".proof\n")
        lines.append("  change MathFleet.W114.Derives 45 47 1 268435456 ([13,19,31,43,47] : List ℕ).toFinset at h\n")
        lines.append("  have e : ([13,19,31,43,47] : List ℕ).toFinset = ({13,19,31,43,47} : Finset ℕ) := by decide\n")
        lines.append("  exact e ▸ h\n")
    return "".join(lines) + "\nend MathFleet.W114.Branch47Upper\n"


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("packet",type=Path)
    cli.add_argument("cuts",type=Path)
    cli.add_argument("destination",type=Path)
    cli.add_argument("--benchmark",nargs="+",type=int)
    args=cli.parse_args()
    packet=json.loads(args.packet.read_text())
    cuts=json.loads(args.cuts.read_text())
    args.destination.mkdir(parents=True,exist_ok=True)
    data=packet_source(packet)
    assert re.search(r'⟨"[A-Za-z0-9+/=]+","[A-Za-z0-9+/=]+",[0-9]+,',data)
    (args.destination/"Branch47Data.lean").write_text(data)
    out=emit(cuts,args.benchmark or [cuts["root"]],not args.benchmark)
    name="Branch47Benchmark" if args.benchmark else "Branch47Upper"
    (args.destination/(name+".lean")).write_text(out)
    print(json.dumps({"packet_bytes":len(data.encode()),"module_bytes":len(out.encode()),"entry":name,
                      "chunks":len(re.findall(r"(?m)^private def v[0-9]+ ",out))}))


if __name__ == "__main__":
    main()
