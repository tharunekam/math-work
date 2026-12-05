"""Generate independent warning-strict modules for the full 262144-state certificate.
Run after make_table.mjs and generate_kernel.py, in this directory.
"""
from pathlib import Path

folder = Path(__file__).resolve().parent
base = (folder / "Four18Table.lean").read_text()
a = base.index("def page0")
b = base.index("def packed ")
c = base.index("def bitNat ")
pages = base[a:b].strip().split("\n\n")
assert len(pages) == 64
for group in range(8):
    path = folder / f"Four18Page{group}.lean"
    path.write_text("import Init\nnamespace Four18\n" +
                    "\n\n".join(pages[8*group:8*group+8]) + "\nend Four18\n")
core = base[c:base.index("end Four18")]
core = core.replace("def holds (s", "def holds (potential : Nat → Nat) (s")
core = core.replace("def block (fromIdx", "def block (potential : Nat → Nat) (fromIdx")
core = core.replace("=> holds (fromIdx+n) false && holds (fromIdx+n) true && block fromIdx n",
                    "=> holds potential (fromIdx+n) false && holds potential (fromIdx+n) true && block potential fromIdx n")
core = core.replace("theorem block_sound {b n", "theorem block_sound (potential : Nat → Nat) {b n")
core = core.replace("(h : block b n", "(h : block potential b n").replace("    holds (b+k) r", "    holds potential (b+k) r")
core += """
def Region (p : Nat → Nat) (lo hi : Nat) : Prop :=
  ∀ s, lo ≤ s → s < hi → ∀ r, holds p s r = true

theorem region_of_block (p : Nat → Nat) (lo n : Nat) (h : block p lo n = true) :
    Region p lo (lo+n) := by
  intro s hlo hhi r
  have hk : s-lo < n := by omega
  have hm := block_sound p h hk r
  rw [show lo+(s-lo)=s by omega] at hm
  exact hm

theorem region_join {p : Nat → Nat} {a b c : Nat} (h : Region p a b) (k : Region p b c) :
    Region p a c := by
  intro s ha hc r
  by_cases hb : s < b
  · exact h s ha hb r
  · exact k s (by omega) hc r
"""
(folder / "Four18Core.lean").write_text("import Init\nnamespace Four18\n"+core+
    "end Four18\n#print axioms Four18.block_sound\n#print axioms Four18.region_of_block\n#print axioms Four18.region_join\n")
imports = "".join(f"import Four18Page{i}\n" for i in range(8))
(folder / "Four18Pages.lean").write_text("import Four18Core\n"+imports+"namespace Four18\n"+base[b:c]+"end Four18\n")

chunks = 64
per_module = 4096
def combine(text, nodes, prefix):
    level = 0
    while len(nodes)>1:
        nxt = []
        for index, ((a,_,left),(_,c,right)) in enumerate(zip(nodes[::2], nodes[1::2])):
            name = f"{prefix}_{level}_{index}"
            text.append(f"theorem {name} : Region potential {a} {c} := region_join {left} {right}")
            nxt.append((a,c,name))
        nodes=nxt
        level+=1
    return nodes[0]
names=[]
for module in range(64):
    text=["import Four18Pages", "namespace Four18"]
    nodes=[]
    for idx in range(per_module//chunks):
        lo=per_module*module+chunks*idx
        name=f"leaf_{module}_{idx}"
        text.extend(["set_option maxRecDepth 16384 in", "set_option maxHeartbeats 16000000 in",
            f"theorem {name} : Region potential {lo} {lo+chunks} := region_of_block potential {lo} {chunks} (by decide)"])
        nodes.append((lo,lo+chunks,name))
    row=combine(text,nodes,f"section_{module}")
    names.append(row)
    text.extend(["end Four18", "#print axioms Four18."+row[2]])
    (folder/f"Four18Section{module}.lean").write_text("\n".join(text)+"\n")
text=[f"import Four18Section{i}" for i in range(64)]+["namespace Four18"]
h=combine(text,names,"global")
text.extend([f"theorem checked : Region potential 0 262144 := {h[2]}","end Four18","#print axioms Four18.checked"])
(folder/"Four18All.lean").write_text("\n".join(text)+"\n")
