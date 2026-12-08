"""Emit the complete stock six-to-seven hereditary certificate."""
import itertools
import json
import sys
from pathlib import Path

packet, table, output = map(Path, sys.argv[1:])
data = json.loads(packet.read_text(encoding="utf8"))
headers = json.loads(table.read_text(encoding="utf8"))["heads"]
output.mkdir(parents=True, exist_ok=True)

def write(n, s):
    (output/(n+".lean")).write_text(s, encoding="utf8", newline="\n")

def packed(word):
    return sum(int(x) << (3*i) for i,x in enumerate(word))

def display(xs):
    return "[" + ",".join(map(str, xs)) + "]"

def bst(xs):
    if len(xs)==1:
        key, mask = xs[0]
        return f"(if x={key} then 0x{mask} else unlimited)"
    mid = len(xs)//2
    return f"(if x<{xs[mid][0]} then\n{bst(xs[:mid])} else\n{bst(xs[mid:])})"

assert len(headers)==573 and len(data["records"])==111 and len(data["seven_words"])==37
header="import SixRootMasks\n\nnamespace Erdos132.SixRootMasks\n"
header+="\ndef unlimited : Nat := 2^1024-1\n"
header+="def headerMask (x : Nat) : Nat := "+bst(headers)+"\n"
header+="def orders : List (List Nat) := ["+",\n  ".join(display(p) for p in itertools.permutations(range(6)))+"]\n"
header+="def targetBank : Array (Nat × Nat) := #["+",".join(f"({1+max(map(int,w))},{packed(w)})" for w in data["seven_words"])+"]\n"
header+="def target (i : Nat) : Nat × Nat := targetBank[i]?.getD (0,0)\n"
header+=r'''
def decodedOrder (raw : Nat) : List Nat := (List.range 6).map fun i => (raw/6^i)%6

def orderCovered (raw : Nat) : Bool :=
  let p := decodedOrder raw
  !(decide p.Nodup) || orders.contains p

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem all_order_codes : (List.range 46656).all orderCovered=true := by decide

end Erdos132.SixRootMasks
#print axioms Erdos132.SixRootMasks.all_order_codes
'''
write("SixRootTables", header)
for i,r in enumerate(data["records"]):
    lifts = ",".join(f"⟨{t['star']},{t['target']},{int(t['sites'],36)},{int(t['colors'],36)}⟩" for t in r["rows"])
    masks = display("0x"+n for n in r["masks"])
    name = f"SixRoot{i:03}"
    s="import SixRootTables\n\nnamespace Erdos132.SixRootMasks\n\nset_option maxRecDepth 150000\nset_option maxHeartbeats 0\n"
    s+=f"\ndef r{i:03} : Root := ⟨{packed(r['base'])},{masks},[{lifts}]⟩\n"
    for suffix,term in [("Orbit",f"r{i:03}.orbitsValid orders headerMask"),("Mask",f"r{i:03}.correctMask headerMask"),
                        ("Cover",f"r{i:03}.cover"),("Lift",f"r{i:03}.eachLift target")]:
        s+=f"\ntheorem row{i:03}{suffix} : {term}=true := by decide\n"
    s+="\nend Erdos132.SixRootMasks\n"
    s+="".join(f"#print axioms Erdos132.SixRootMasks.row{i:03}{suffix}\n" for suffix in ["Orbit","Mask","Cover","Lift"])
    write(name,s)

ids=range(111)
result="\n".join(f"import SixRoot{i:03}" for i in ids)+"\n\nnamespace Erdos132.SixRootMasks\n"
result+="\ndef allSix : List Root := "+display(f"r{i:03}" for i in ids)+"\n"
result+="\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
for suffix,term in [("Orbit","fun r => r.orbitsValid orders headerMask"),("Mask","fun r => r.correctMask headerMask"),
                    ("Cover","Root.cover"),("Lift","fun r => r.eachLift target")]:
    result+=f"\ntheorem all{suffix} : allSix.all ({term})=true := by\n"
    result+="  simp [allSix,"+",".join(f"row{i:03}{suffix}" for i in ids)+"]\n"
result+=r'''
theorem seven_from_six (r : Root) (hr : r∈allSix) {s : Nat} (under : s<4096)
    (erasures : ∀ i<6,∃ b∈allSix,∃ p∈orders,
      subSignature r.word i (projection s i)=permSignature b.word p) :
    ∃ t∈r.lifts, t.star=s ∧ t.target<37 ∧
      Erdos132.PackedSubword.accepts 7 4 7 (target t.target).1 (extendedWord r.word s)
        (target t.target).2 t.sites t.colors=true := by
  obtain ⟨t,ht,hs⟩ := lift_from_erasures allSix orders headerMask allOrbit r
    (List.all_eq_true.mp allMask r hr) (List.all_eq_true.mp allCover r hr) under erasures
  refine ⟨t,ht,hs,target_bound r target (List.all_eq_true.mp allLift r hr) ht,?_⟩
  rw [←hs]
  exact exact_lift r target (List.all_eq_true.mp allLift r hr) ht

end Erdos132.SixRootMasks
#print axioms Erdos132.SixRootMasks.seven_from_six
'''
write("SixRootComplete", result)
print(json.dumps({"six_roots":111,"six_permutations":720,"headers":len(headers),"raw_stars":111*4096,
                  "checked_lifts":sum(len(r['rows']) for r in data["records"])}))
