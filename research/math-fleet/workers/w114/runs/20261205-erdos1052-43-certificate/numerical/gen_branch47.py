"""Emit the compact Lean source for the complete W114 global 47 witness."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re



def natural(x):
    value = int(x)
    if value < 0 or str(value) != str(x):
        raise ValueError(f"invalid natural number: {x}")
    return str(value)


def array(xs):
    return "[" + ",".join(map(natural, xs)) + "]"


HEADER = """import MathFleet.W114.Forest47
import MathFleet.W114.Branch47Data

/-! Topologically ordered local derivations for the 369516-state 47 branch. -/

namespace MathFleet.W114.Branch47Upper

open MathFleet.W114.Forest47 MathFleet.W114.Stream47 MathFleet.W114.ZeroThree
open MathFleet.W114.Branch47Data

private def factors : Array ℕ := #FACTOR_DICTIONARY



private def encoded : Array ℕ := #[ENCODED_SPECS]

private def readNat (s : ℕ) : ℕ × ℕ := go 32 s 0 1
where
  go : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
    | 0, s, v, _ => (v,s)
    | n+1, s, v, power =>
      let b := s%256
      let w := v + b%128*power
      if b < 128 then (w,s/256) else go n (s/256) w (128*power)

private def numbers : ℕ → ℕ → List ℕ × ℕ
  | 0, s => ([],s)
  | n+1, s =>
    let (v,s) := readNat s
    let (rest,s) := numbers n s
    (v::rest,s)

private structure Spec where
  root : Node
  prior : ℕ
  before : Position
  after : Position

private def mkPos (bit offset index next : ℕ) : Position :=
  ⟨bit,offset,index,if next=0 then endIndex else index+next-1⟩

private def decode (i : ℕ) : Spec :=
  let s := (encoded[i]?).getD 0
  let (l,j) := readNat s
  let (c,j) := readNat j
  let (e,j) := readNat j
  let (len,j) := readNat j
  let (ids,j) := numbers len j
  let xs := ids.map fun k => (factors[k]?).getD 0
  let (prior,j) := readNat j
  let (b,j) := readNat j
  let (o,j) := readNat j
  let (t,j) := readNat j
  let (nx,j) := readNat j
  let (db,j) := readNat j
  let (doff,j) := readNat j
  let (dt,j) := readNat j
  let (dn,_) := readNat j
  ⟨⟨l,xs.foldl max 0,c,2^e,xs⟩,prior,mkPos b o t nx,mkPos (b+db) (o+doff) (t+dt) dn⟩

private structure Z where
  root : ZeroThree.State
  cuts : List ZeroCut
  prior : ℕ
  before : Position
  after : Position

private structure M where
  root : Node
  zeros : List ZeroCut
  positives : List PositiveCut
  prior : ℕ
  before : Position
  after : Position


private def z (i : ℕ) (zs : List ZeroCut) : Z :=
  let s := decode i
  ⟨(s.root.level,s.root.lower,s.root.scale,s.root.factors),zs,s.prior,s.before,s.after⟩

private def m (i : ℕ) (zs : List ZeroCut) (ps : List PositiveCut) : M :=
  let s := decode i
  ⟨s.root,zs,ps,s.prior,s.before,s.after⟩

private abbrev Z.ok (x : Z) : Prop := (runZero x.root x.cuts packet x.prior x.before).1 = true

private abbrev M.ok (x : M) : Prop :=
  (runMixed x.zeros x.positives packet x.root.level x.root.lower x.root.threes
    x.root.scale x.root.factors x.prior x.before).1 = true

private def Z.cut (x : Z) (h : x.ok) : ZeroCut :=
  ⟨⟨x.root, verifyZeroChunk _ x.cuts packet x.prior x.before h⟩, x.after⟩

private def M.cut (x : M) (h : x.ok) : PositiveCut :=
  ⟨x.root, verifyMixedChunk _ x.zeros x.positives packet x.prior x.before h, x.after⟩

private theorem compute {b : Bool} (h : b = true := by
    set_option maxRecDepth 32768 in
      set_option maxHeartbeats 10000000 in decide +kernel) : b = true := h

"""


def varint(n):
    value = int(n)
    if value < 0:
        raise ValueError("negative natural field")
    buf = bytearray()
    while value > 127:
        buf.append((value & 127) | 128)
        value >>= 7
    buf.append(value)
    return bytes(buf)


def encode_cut(record, lookup):
    state = record["state"]
    D = int(state["D"])
    assert D > 0 and D & (D-1) == 0
    xs = record["native_xs"]
    assert max(map(int,xs)) == int(state["b"]) and sorted(map(int,xs)) == sorted(map(int,state["X"]))
    upper = record["parentZ"] or 0
    begin, end = record["begin"], record["end"]
    def next_offset(c):
        return 0 if c["next"] == -1 else c["next"] - c["index"] + 1
    fields = [state["level"], state["c"], D.bit_length()-1, len(xs), *(lookup[int(f)] for f in xs),
              upper, begin["bit"], begin["byte"], begin["index"], next_offset(begin),
              end["bit"]-begin["bit"], end["byte"]-begin["byte"], end["index"]-begin["index"], next_offset(end)]
    blob = b"".join(varint(v) for v in fields)
    word = int.from_bytes(blob, "little")
    rest = word
    for expected in fields:
        value = shift = 0
        while True:
            b = rest & 255
            rest >>= 8
            value += (b & 127) << shift
            if b < 128:
                break
            shift += 7
        assert value == int(expected)
    assert rest == 0
    return hex(word)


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
    encoded = [encode_cut(r,lookup) for r in entries]
    lines = [HEADER.replace("FACTOR_DICTIONARY",array(factors)).replace("ENCODED_SPECS",",".join(encoded))]
    for i in sorted(selected):
        r = entries[i]
        s = r["state"]
        positive = int(s["c"]) > 0
        def refs(positive):
            return "[" + ",".join("v"+str(d)+".cut h"+str(d) for d in r["deps"] if (int(entries[d]["state"]["c"])>0)==positive) + "]"
        parts = ["m" if positive else "z",str(i),refs(False)]
        if positive:
            parts.append(refs(True))
        else:
            assert refs(True)=="[]"
        lines.append("private def v"+str(i)+" := "+" ".join(parts)+"\n")
        lines.append("private theorem h"+str(i)+" : v"+str(i)+".ok := compute\n")
    if not final:
        for i in sorted(set(roots)):
            if int(entries[i]["state"]["c"])>0:
                lines.append("theorem benchmark_"+str(i)+" : Goal v"+str(i)+".root := (v"+str(i)+".cut h"+str(i)+").proof\n")
            else:
                lines.append("theorem benchmark_"+str(i)+" : StateValid v"+str(i)+".root := (v"+str(i)+".cut h"+str(i)+").certified.proof\n")
    if final:
        i=cuts["root"]
        assert sorted(selected)==list(range(len(entries)))
        assert entries[i]["native_xs"]==[13,19,31,43,47]
        lines.append("\ntheorem closed_45_47_1_268435456_13_19_31_43_47 :\n")
        lines.append("    MathFleet.W114.Derives 45 47 1 268435456 {13,19,31,43,47} := by\n")
        lines.append("  have h := (v"+str(i)+".cut h"+str(i)+").proof\n")
        lines.append("  change MathFleet.W114.Derives 45 47 1 268435456 ([13,19,31,43,47] : List ℕ).toFinset at h\n")
        lines.append("  have e : ([13,19,31,43,47] : List ℕ).toFinset = ({13,19,31,43,47} : Finset ℕ) := by decide\n")
        lines.append("  exact e ▸ h\n")
    return "".join(lines) + "\nend MathFleet.W114.Branch47Upper\n"



def apply_degree_cursors(cuts, degree):
    version = degree["format"]
    if version not in ("W114-degree-v1", "W114-degree-v2") or degree["root"] != cuts["root"]:
        raise ValueError("the degree stream does not cover the same root")
    rows = cuts["chunks"]
    positions = degree["cut_start_end"]
    assert len(positions) == len(rows)
    keys = ["bit", "byte", "index", "next"]
    if version == "W114-degree-v2":
        assert degree["columns"] == keys
    for row, (index, start, stop) in zip(rows, positions):
        assert row["id"] == index
        if version == "W114-degree-v1":
            row["begin"]["bit"], row["end"]["bit"] = start, stop
        else:
            for name, cursor in (("begin",start),("end",stop)):
                assert len(cursor) == len(keys)
                assert row[name]["index"] == cursor[2]
                row[name] = dict(zip(keys, cursor))
        for name in ("begin","end"):
            q=row[name]
            assert 0<=q["bit"]<=degree["cut_bits"] and 0<=q["byte"]<=degree["sparse_bytes"]
            assert 0<=q["index"]<=degree["nonterminals"] and (q["next"]==-1 or q["next"]>=q["index"])
    for row in rows:
        for key in keys[:3]:
            assert row["begin"][key] <= row["end"][key]
            for dep in row["deps"]:
                assert row["begin"][key] <= rows[dep]["begin"][key] <= rows[dep]["end"][key] <= row["end"][key]
    root = rows[cuts["root"]]
    assert root["begin"]["bit"] == 0 and root["end"]["bit"] == degree["cut_bits"]
    assert root["end"]["byte"] == degree["sparse_bytes"]
    assert root["end"]["index"] == degree["nonterminals"] and root["end"]["next"] == -1

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("cuts",type=Path)
    cli.add_argument("degree_cursors",type=Path)
    cli.add_argument("destination",type=Path)
    cli.add_argument("--benchmark",nargs="+",type=int)
    args=cli.parse_args()
    cuts=json.loads(args.cuts.read_text())
    apply_degree_cursors(cuts, json.loads(args.degree_cursors.read_text()))
    args.destination.mkdir(parents=True,exist_ok=True)
    out=emit(cuts,args.benchmark or [cuts["root"]],not args.benchmark)
    name="Branch47Benchmark" if args.benchmark else "Branch47Upper"
    (args.destination/(name+".lean")).write_text(out)
    print(json.dumps({"module_bytes":len(out.encode()),"entry":name,
                      "chunks":len(re.findall(r"(?m)^private def v[0-9]+ ",out))}))


if __name__ == "__main__":
    main()
