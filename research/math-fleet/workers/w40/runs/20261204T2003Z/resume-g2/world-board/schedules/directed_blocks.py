"""Pack directions of selected clause heads in the exact W40Joint table order."""
import argparse
import hashlib
import json
import lzma
import math
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
for label in ["common", "schedule", "directions", "cnf", "out"]:
    parser.add_argument(label, type=Path)
args = parser.parse_args()
here = Path(__file__).resolve().parent
args.out.mkdir(exist_ok=True, parents=True)
original, = json.loads(lzma.decompress(args.schedule.read_bytes()))
directions = json.loads(lzma.decompress(args.directions.read_bytes()))
rows = [list(map(int, line.split()[:-1])) for line in args.cnf.read_text().splitlines() if line and line[0] not in "cp"]
ids = sorted({j for wave in original for j in wave})
ranks = {j:k for k,j in enumerate(ids)}
assert len(ids) == 8779 and len(original) == len(directions) == 22
pages = math.ceil(len(ids)/256)
source = args.common.read_text()

def read_table(kind):
    arrays = []
    for line in source.splitlines():
        prefix = "private def "+kind
        if line.startswith(prefix):
            label, _, value = line[len(prefix):].partition(" : Array Nat := #[")
            if label.isdecimal():
                assert int(label) == len(arrays)
                arrays.append([int(n,0) for n in value.removesuffix("]").split(",")])
    return arrays

table = read_table("rowPage")
mask_pages = read_table("wave")
for i, clause_id in enumerate(ids):
    value = (table[i//256][(i//8)%32] >> (68*(i%8))) % (1<<68)
    assert value%65536 == clause_id
    word = value >> 16
    for literal in rows[clause_id]:
        assert word%4096 == 2*(abs(literal)-1)+int(literal>0)
        word >>= 12
    assert word == 1

body = (here/"Directed.lean").read_text().split("def check (regions",1)[0].replace("import SharedGeometry", "import Common")
blocks = []
for w, (wave, directed) in enumerate(zip(original, directions, strict=True)):
    assert wave == [i for i,_ in directed] == sorted(set(wave))
    selected = [[] for _ in range(pages)]
    for clause_id,m in directed:
        rank = ranks[clause_id]
        assert 0 < m < 1 << len(rows[clause_id])
        selected[rank//256].append((rank,m))
    words = []
    for p, entries in enumerate(selected):
        assert sum(1<<(j%256) for j,_ in entries) == mask_pages[w][p]
        packed = sum(val << (4*k) for k, (_,val) in enumerate(entries))
        # Re-read each word using the identical low-first shifts as the Lean decoder.
        assert [packed>>(4*k)&15 for k in range(len(entries))] == [v for _,v in entries]
        words.append(hex(packed) if packed else "0")
    blocks.append(selected)
    body+=f'private def dirs{w} : Array Nat := #['+','.join(words)+']\n'
body+='def directionPages : Array (Array Nat) := #['+','.join('dirs'+str(i) for i in range(len(directions)))+']\n'
body+="""
def withDirections : List Nat → Nat → List (Nat × Nat)
  | [],_ => []
  | j::js,d => (j,d%16)::withDirections js (d>>>4)

def directedBlock (wave page : Nat) : List (Nat × Nat) :=
  let mask := (((W40Joint.waveMasks[wave]?).getD #[])[page]?).getD 0
  let packed := (((directionPages[wave]?).getD #[])[page]?).getD 0
  withDirections (W40Joint.bits (256*page) 256 mask) packed

def applyBlock (mask : Nat) (before : Board) (wave page : Nat) : Board :=
  applyRows W40Joint.read mask (directedBlock wave page) before

theorem block_good {v : Nat → Bool} {r : Nat} (modeled : ∀ j,modelsClause v (W40Joint.read j))
    (mask : Nat) (before : Board) (wave page : Nat) (ok : Good v r before) :
    Good v r (applyBlock mask before wave page) :=
  apply_good W40Joint.read modeled mask (directedBlock wave page) before ok
end W40DirectedWorlds
#print axioms W40DirectedWorlds.block_good
"""
(args.out/"DirectedBlocks.lean").write_text(body)
demo = """import DirectedBlocks
namespace W40DirectedDemo
open W40PackedBoard W40DirectedWorlds
"""
for wave,page in [(0,0),(7,18),(21,34)]:
    xs=blocks[wave][page]
    seq='['+','.join('('+str(k)+','+str(val)+')' for k,val in xs)+']'
    demo+=f'set_option maxRecDepth 8192 in\nexample : directedBlock {wave} {page} = {seq} := by decide +kernel\n'
demo += '''def firstRow := W40Joint.read 0
def seed : Board := put ⟨1,W40MaskTrie.Trie.empty⟩ (neg firstRow[1]!) 1
'''
demo+='end W40DirectedDemo\n'
(args.out/"DirectedBlocksTest.lean").write_text(demo)
hash_file=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
out={"inputs":{p.name:hash_file(p) for p in [args.common,args.schedule,args.directions,args.cnf]},"source_sha256":hash_file(args.out/"DirectedBlocks.lean"),"source_bytes":len(body.encode()),"waves":len(directions),"pages_per_wave":pages,"distinct_rows":len(ids),"ordered_visits":sum(map(len,directions)),"selected_heads":sum(m.bit_count() for xs in directions for _,m in xs),"minimum_mask_bits":4*sum(map(len,directions))}
(args.out/"directed-blocks-summary.json").write_text(json.dumps(out,indent=2)+'\n')
