"""Benchmark normalized trie checkpoints against the real first 17,329-world seed and scheduled row visits."""
import argparse,hashlib,json,lzma
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__);p.add_argument('raw',type=Path);p.add_argument('out',type=Path)
a=p.parse_args();a.out.mkdir(exist_ok=True,parents=True);raw=lzma.decompress(a.raw.read_bytes());assert hashlib.sha256(raw).hexdigest()=='7e04f58a35ff69647e4b927ebc7915a1814d83656f6dad8b51bdc715dcfde6e3'
values=[int(x,16) for x in raw.decode().splitlines()];lines=['import Common','namespace W40SeedBenchmark','open W40MaskTrie']
def emit(vertices,depth,label):
    if not vertices:return '(.empty)'
    value=vertices.pop(0,0);left={};right={}
    for key,mask in vertices.items():
        (left if (key-1)%2==0 else right)[(key-1)//2]=mask
    l=emit(left,depth+1,label+'l');r=emit(right,depth+1,label+'r')
    term=f'(.node {value:#x} {l} {r})'
    if depth%3==0:
        lines.append(f'def {label} : Trie := {term}');return label
    return term
root=emit({k:x for k,x in enumerate(values) if x},0,'seed')
lines+=['def board : W40PackedBoard.Board := ⟨17329,'+root+'⟩','end W40SeedBenchmark']
(a.out/'ActualBoard.lean').write_text('\n'.join(lines)+'\n')
head='''import ActualBoard
namespace W40GlobalChunk
open W40PackedBoard W40Joint W40SeedBenchmark
def mask := (1 <<< 17329)-1
def block (n : Nat) := (numbers ((waveMasks[0]?).getD #[])).take n
'''
for n in [8,32,96,256]:
    s=head+f'''set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def normalized : {{b : Board // sweep ((block {n}).map read) mask board = b}} := by
  refine ⟨?value, ?equal⟩
  case equal => conv => lhs; reduce
theorem checked : sweep ((block {n}).map read) mask board = normalized.val := normalized.property
end W40GlobalChunk
#print axioms W40GlobalChunk.checked
'''
    (a.out/f'Global{n}.lean').write_text(s)
