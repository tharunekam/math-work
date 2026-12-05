"""Generate identical mid-run cutpoints with three short levels of literal-indexed arrays."""
from pathlib import Path
import argparse,lzma
p=argparse.ArgumentParser(description=__doc__);p.add_argument('masks',type=Path);p.add_argument('out',type=Path);a=p.parse_args();a.out.mkdir(parents=True,exist_ok=True)
b=[int(s,16) for s in lzma.decompress(a.masks.read_bytes()).decode().splitlines()]
b += [0]*(4096-len(b))
s=['import Mid','namespace W40Paged','open W40PackedBoard W40Joint','abbrev Grid := Array (Array (Array Nat))']
for i in range(256):s.append('private def p'+str(i)+' : Array Nat := #['+','.join(map(hex,b[16*i:16*i+16]))+']')
for i in range(16):s.append('private def group'+str(i)+' : Array (Array Nat) := #['+','.join(f'p{16*i+j}' for j in range(16))+']')
s+=['def board : Grid := #['+','.join(f'group{i}' for i in range(16))+']','''
def get (b : Grid) (i : Nat) : Nat :=
  let group := (b[i/256]?).getD #[]
  let page := (group[i/16%16]?).getD #[]
  (page[i%16]?).getD 0

def put (b : Grid) (i bits : Nat) : Grid :=
  if bits = 0 then b else
    let group := (b[i/256]?).getD #[]
    let page := (group[i/16%16]?).getD #[]
    let old := (page[i%16]?).getD 0
    let v := old ||| bits
    if old = v then b else
      b.setIfInBounds (i/256) (group.setIfInBounds (i/16%16) (page.setIfInBounds (i%16) v))

def intersect (b : Grid) (m : Nat) : List Lit → Nat
  | [] => m
  | l::ls => get b (key (neg l)) &&& intersect b m ls

def directed (snap : Grid) (m : Nat) : List Lit → List Lit → Nat → Grid → Grid
  | _,[],_,s => s
  | done,x::xs,d,s =>
    if d=0 then s else
    let next := if d.testBit 0 then put s (key x) (intersect snap m (done++xs)) else s
    directed snap m (x::done) xs (d/2) next

def update (s : Grid) (op : Nat) := directed s W40Mid.mask [] (read (op/16)) (op%16) s
end W40Paged''']
(a.out/'Paged.lean').write_text('\n'.join(s)+'\n')
for name,opplan in [('Paged0','([] : List Nat)'),('Paged128','W40Mid.ops'),('Paged512','Scale512.plan')]:
    extra='import Scale512\n' if name=='Paged512' else ''
    (a.out/(name+'.lean')).write_text(f'''import Paged
{extra}namespace {name}
open W40Paged
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def normalized : {{b : Grid // {opplan}.foldl update board = b}} := by
  refine ⟨?value, ?equal⟩
  case equal => conv => lhs; reduce
theorem checked : {opplan}.foldl update board = normalized.val := normalized.property
end {name}
#print axioms {name}.checked
''')
