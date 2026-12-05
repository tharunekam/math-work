"""Render an order-ten certificate from verified representative, extension, and coloring data."""
import argparse
import json
from collections import Counter
from pathlib import Path

PARENT = "R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H1_R1"
GROUP = 24
OPTIONS = "set_option maxRecDepth 32768 in\nset_option maxHeartbeats 64000000 in\n"
DOC = """/-!
The ten-index case with all supports of size two or three. Each of the 1,681
rows colors a complete triple packing with all its permissible pairs, and
the 17,702 transitions account for every legal triple addition. The kernel
checks the color classes and relabelings before applying catalog induction.
The semantic catalog and bit-mask operations adapt the upstream order-below-ten
proof credited to @zarnab222-dev, Git blob f7428b0ba199759153337c70be09987be14cab84.
-/"""

def pack(values, width):
    return sum(v << (width * i) for i, v in enumerate(values))

def nums(xs):
    return "[" + ",".join(map(str, xs)) + "]"

def arr(xs):
    return "#[" + ",".join(xs) + "]"

def make(inputs, reps, output, probe):
    ndata = json.loads(reps.read_text())
    blocks = [sorted(sum(1 << p for p in ndata["triples"][j]) for j in r)
              for r in ndata["representatives"]]
    colors = json.loads((inputs/"colors.json").read_text())
    transitions = json.loads((inputs/"transitions.json").read_text())
    assert len(blocks) == len(colors) == len(transitions) == 1681
    freqs = Counter(p for ext in transitions for _, _, p in ext)
    perms = sorted(freqs, key=lambda p: (-freqs[p],p))
    code = {p: i for i,p in enumerate(perms)}
    assert len(perms) <= 4096 and len(blocks) <= 2048
    core = (inputs/"Core.inc").read_text().strip()
    src = ["import Mathlib" if probe else f"import OMAReductions.{PARENT}", DOC, core,
           "namespace E19TenData\n\nopen E19TenCert"]
    permnames=[]
    for k in range(0,len(perms),64):
        name=f"p{k//64}";permnames.append(name)
        src.append(f"private def {name} : Array Nat := " + arr(map(str,perms[k:k+64])))
    src.append("private def permTable : Array (Array Nat) := "+arr(permnames))
    src.append("""private def unpackClass : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, word => if word = 0 then [] else (word % 1024) :: unpackClass k (word >>> 10)

private def unpackExtensions : List Nat → Nat → List (Nat × Nat × Nat)
  | [], _ => []
  | b :: bs, w =>
    let idx := (w >>> 11) % 4096
    (b, w % 2048, permTable[idx / 64]![idx % 64]!) :: unpackExtensions bs (w >>> 23)

private def row (bs groups : List Nat) (w : Nat) : Row :=
  ⟨bs, groups.map (unpackClass 5), unpackExtensions ((quickTripleMasks 10).filter (quickFits bs)) w⟩""")
    bnames=[];dnames=[];lemmas=[];projections=[]
    for start in range(0,len(blocks),GROUP):
        name=f"b{start//GROUP}";bnames.append(name)
        src.append(f"private def {name} : Array (List Nat) := "+arr(map(nums,blocks[start:start+GROUP])))
    src.append("private def blocks : Array (List Nat) := "+" ++ ".join(bnames))
    for start in range(0,len(blocks),GROUP):
        if probe and start not in (0,GROUP*44):continue
        j=start//GROUP;b=f"b{j}";d=f"d{j}";dnames.append(d);rows=[]
        for off,bs in enumerate(blocks[start:start+GROUP]):
            i=start+off;gs=colors[i];ext=transitions[i]
            assert len(gs)==10 and all(len(g)<=5 for g in gs)
            assert [m for m,_,_ in ext]==sorted(m for m,_,_ in ext)
            words=[dst+(code[perm]<<11) for _,dst,perm in ext]
            assert all(0<=word<2**23 for word in words)
            rows.append(f"row ({b}[{off}]!) "+nums(pack(g,10) for g in gs)+" "+str(pack(words,23)))
        src.append(f"private def {d} : Array Row := #[\n"+",\n".join(rows)+"\n]")
        pr=f"eq{j}";ok=f"verified{j}";projections.append(pr);lemmas.append(ok)
        src.append(OPTIONS+f"private theorem {pr} : {b} = {d}.map Row.blocks := by\n  decide +kernel")
        src.append(OPTIONS+f"private theorem {ok} : {d}.all (quick 10 blocks) = true := by\n  decide +kernel")
    if not probe:
        src += ["private def rows : Array Row := "+" ++ ".join(dnames),
             "private theorem project : blocks = rows.map Row.blocks := by\n  simp only [blocks, rows, Array.map_append, "+", ".join("← "+pr for pr in projections)+"]",
             "private theorem verified : rows.all (quick 10 blocks) = true := by\n  simp only [rows, Array.all_append, "+", ".join(lemmas)+", Bool.and_self]",
             "private theorem accepted : certified 10 rows = true :=\n  certified_of_quick 10 rows blocks project verified", "end E19TenData",
             OPTIONS+f"theorem OMA.solution : OMA.{PARENT}.H2 := by\n  intro L small linear _ _ _ _ upper\n  exact E19TenCert.solve (n := 10) (by decide) E19TenData.rows ⟨0, by decide⟩ rfl\n    E19TenData.accepted L (fun A h => ⟨small A h, upper A h⟩) linear"]
    else:src.append("end E19TenData")
    output.parent.mkdir(parents=True,exist_ok=True)
    output.write_text("\n\n".join(src)+"\n")
    print(output,output.stat().st_size)
    assert output.stat().st_size<=512*1024

if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs",type=Path);parser.add_argument("representatives",type=Path)
    parser.add_argument("output",type=Path);parser.add_argument("--probe",action="store_true")
    args=parser.parse_args()
    make(args.inputs,args.representatives,args.output,args.probe)
