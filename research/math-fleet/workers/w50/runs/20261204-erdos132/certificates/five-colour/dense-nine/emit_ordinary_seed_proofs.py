"""Emit stock Lean proofs of all 9,477 ternary extension row decisions.

This generator replays the exact negative chart indices and keys from checked-in
certificates, then prints independent kernel decisions. The data cannot make
a wrong geometric rejection pass: check requires the selected layout belongs
to the allowed layout list and its actual normalized word fails recognizes.
"""
import hashlib
import itertools
import json
import sys
from pathlib import Path

PINS = {
    "seven": "b5d0ec6f64f8406e7c0b4626f69f62f48e80a00f18f81e9b4b3a866df8c8fd67",
    "eight": "8955bc8fa2da1b2e37465df7f718d22d993ac473d4640117171d1fb1d5e93cb4",
}
CAT = "896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e"
NAMESPACE = "Erdos132.DenseProjection.OrdinarySeed"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def normalized(digits):
    names = {}
    total = 0
    for c in digits:
        if c not in names:
            names[c] = len(names)
        total = 4 * total + names[c]
    return total


def array(xs):
    return "#[" + ",".join(map(str, xs)) + "]"


def ls(xs):
    return "[" + ",".join(map(str, xs)) + "]"


def write(path, lines):
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def module(imports):
    return (["module", "prelude"] + ["public import " + name for name in imports] +
            ["public section", "namespace " + NAMESPACE, "set_option maxHeartbeats 0",
             "set_option maxRecDepth 100000"])


def main():
    primary, directory, out = map(Path, sys.argv[1:])
    raw = primary.read_bytes()
    assert sha(raw) == CAT
    templates = {}
    for line in raw.decode().splitlines():
        rid, flag, n, word = line.split()
        if flag == "K":
            templates[int(rid)] = (int(n), tuple(map(int, word)))
    out.mkdir(exist_ok=True, parents=True)
    manifest = []
    for label, pin in PINS.items():
        raw = (directory/(label+".json")).read_bytes()
        assert sha(raw) == pin
        data = json.loads(raw)
        for record in data["witnesses"]:
            rid = record["root"]
            n, digits = templates[rid]
            total = 3**n
            root = sum(c * 4**i for i, c in enumerate(digits))
            edges = dict(zip(itertools.combinations(range(n), 2), digits))
            layouts = data["slices"]
            assert all(len(p) == len(set(p)) == 6 and all(0 <= k <= n for k in p) for p in layouts)
            packing = [sum(v * 8**i for i,v in enumerate(p)) for p in layouts]
            positive, targets, selectors = [], [], []
            assert len(record["outcomes"]) == total
            for row, (slot, number) in enumerate(record["outcomes"]):
                if slot < 0:
                    result = data["positive"][number]
                    assert result["root"] == rid and result["code"] == row
                    positive.append(row)
                    targets.append(result["target"])
                    selectors.append(0)
                    continue
                p = layouts[slot]
                def edge(a,b):
                    u,v = sorted((p[a],p[b]))
                    return row // 3**u % 3 if v==n else edges[(u,v)]
                assert number == normalized(edge(a,b) for a,b in itertools.combinations(range(6),2))
                selectors.append(packing[slot])
            chunks, start = [], 0
            dname = "OrdinarySeedData"+str(rid)
            lines = module(["OrdinarySeedCore"])
            chunk_names=[]
            for page,off in enumerate(range(0,total,64)):
                cn = "s"+str(rid)+"Rows"+str(page)
                chunk_names.append(cn)
                lines.append("@[expose] def "+cn+" : Array Nat := "+array(selectors[off:off+64]))
            key="case"+str(rid)
            lines.extend(["@[expose] def "+key+" : Evidence := {",
                          "  order := "+str(n), "  root := "+str(root),
                          "  layouts := "+ls(packing), "  positive := "+ls(positive),
                          "  selectors := "+array(chunk_names)+" }",
                          "theorem "+key+"_layouts : legal "+key+"=true := by decide +kernel", "end "+NAMESPACE])
            write(out/(dname+".lean"),lines)
            for page,off in enumerate(range(0,total,64)):
                width=min(64,total-off)
                m="OrdinarySeed"+str(rid)+"Page"+str(page)
                th="seed"+str(rid)+"Page"+str(page)
                write(out/(m+".lean"),module([dname])+[
                       "theorem "+th+" : ∀ r : Fin "+str(width)+", check "+key+" ("+str(off)+"+r.val)=true :=",
                       "  by decide +kernel","end "+NAMESPACE,"#print axioms "+NAMESPACE+"."+th])
                chunks.append({"module":m,"theorem":th,"start":off,"width":width})
            final="OrdinarySeed"+str(rid)+"Checked"
            lines=module([p["module"] for p in chunks])
            lines+=["theorem "+key+"_checked (r : Fin "+str(total)+") : check "+key+" r.val=true := by",
                    "  have limit := r.isLt"]
            for page,entry in enumerate(chunks):
                off,width=entry["start"],entry["width"]
                end=off+width
                if page+1 < len(chunks):
                    lines.append("  by_cases cut"+str(page)+" : r.val < "+str(end))
                    indent="  · "
                else:
                    indent="  "
                lines.append(indent+"have lower : "+str(off)+"≤r.val := by omega")
                lead="    " if page+1<len(chunks) else "  "
                lines.extend([lead+"let j : Fin "+str(width)+" := ⟨r.val-"+str(off)+",by omega⟩",
                              lead+"have e : "+str(off)+"+j.val=r.val := by dsimp [j]; omega",
                              lead+"simpa only [e] using "+entry["theorem"]+" j"])
            endpoint = "False" if not positive else "r.val="+str(positive[0])
            assert len(positive)<=1
            lines+=["theorem "+key+"_physical (r : Fin "+str(total)+")",
                    "    (h : ∀ c, (chartVertices c).Nodup → (∀ v∈chartVertices c, v≤"+str(n)+") →",
                    "       AllSix.recognizes (selectedWord "+key+".order "+key+".root r.val c)=true) :",
                    "    "+endpoint+" := by",
                    "  have p := permitted_of_check "+key+" r.val ("+key+"_checked r) (fun c hc =>",
                    "    h c (required_layout "+key+" "+key+"_layouts c hc).1 (required_layout "+key+" "+key+"_layouts c hc).2)",
                    "  simpa ["+key+"] using p",
                    "end "+NAMESPACE,"#print axioms "+NAMESPACE+"."+key+"_physical"]
            write(out/(final+".lean"),lines)
            manifest.append({"root":rid,"data":dname,"pages":chunks,"aggregate":final,
                             "rows":total,"positive":positive,"targets":targets})
    (out/"ordinary-seed-manifest.json").write_text(json.dumps(manifest,indent=2)+"\n")
    assert sum(r["rows"] for r in manifest)==9477
    assert [v for r in manifest for v in r["positive"]]==[66,652,364]


if __name__ == "__main__":
    main()
