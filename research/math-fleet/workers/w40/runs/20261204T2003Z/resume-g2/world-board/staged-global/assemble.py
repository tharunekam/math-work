"""Build a single-file exact geometric proof with independently normalized full-board page intervals."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import argparse,json,lzma

here=Path(__file__).resolve().parent
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('seeded',type=Path)
p.add_argument('schedule',type=Path)
p.add_argument('out',type=Path)
a=p.parse_args()
def body(path):
    return '\n'.join(l for l in path.read_text().splitlines() if not l.startswith(('import ','#print axioms '))).strip()+'\n'
def digest(raw):return sha256(raw).hexdigest()
src=lzma.decompress(a.seeded.read_bytes())
assert digest(src)=='59bbe657bda53041c05f655b1762809fa28c2984659ca56e2369bb9fff67ea8d'
s=src.decode(); schedule=lzma.decompress(a.schedule.read_bytes())
assert digest(schedule)=='6aad15685cd430131cbc2ba8c37aa805a374d45a1faa5d8b784a66e5bc8b727d'
waves=json.loads(schedule)[0];ids=sorted({r for w in waves for r in w});ranks={r:i for i,r in enumerate(ids)}
assert len(ids)==8779
blocks=[]
for w,rs in enumerate(waves):
    assert list(rs)==sorted(rs)
    bins=Counter(ranks[x]//256 for x in rs)
    start=0;count=0
    for page in range(35):
        n=bins[page]
        if count>0 and count+n>275:
            blocks.append((w,start,page-start,count));start=page;count=0
        count+=n
    if count:blocks.append((w,start,35-start,count))
assert sum(n for *_,n in blocks)==74055
a.out.mkdir(exist_ok=True,parents=True)
text=['namespace W40WaveTape','open W40Joint','']
for i,(w,first,length,n) in enumerate(blocks,1):
    old='initial' if i==1 else 'b'+str(i-1)
    text+=['set_option maxRecDepth 100000 in','set_option maxHeartbeats 100000000 in',f'def b{i} := advance {old} {w} {first} {length} (by','  refine ⟨?value,?same⟩','  case same => conv => lhs; reduce)']
text+=['end W40WaveTape']
def start(i):
    return '\n'.join(text[:3+i*5]+['end W40WaveTape'])+'\n'
(a.out/'StageSample.lean').write_text('import Carry\n'+start(2)+'#print axioms W40WaveTape.b2\n')
section='\n'.join(text)+'\n'
j=s.index('def cachedCheck ');k=s.index('end W40Joint',j)
tail=s[s.rindex('namespace W40Joint',0,j):j]
new=s[:s.rindex('namespace W40Joint',0,j)]
for f in [here.parent/'trie'/'TrieUpdate.lean',here.parent/'trie'/'TrieFastSweep.lean',here/'Carry.lean']:
    new+='\n'+body(f)+'\n'
new+=section+'\n'+tail+f'def closed := (conflicts W40WaveTape.b{len(blocks)}.val 1040 &&& W40WaveTape.mask) == W40WaveTape.mask\n'
new+='''def Passed := Audited ∧ closed = true
theorem geometric {i : Nat} (low : i<1899) (verified : Passed) {h : Coloring}
    (hp : Holds h (cube (left (record i)))) (hq : Holds (mirror h) (cube (right (record i)))) : Target h :=
  W40WaveTape.result low verified.1 _ verified.2 hp hq
'''.replace('result low verified.1 _ verified.2', f'result low verified.1 W40WaveTape.b{len(blocks)} verified.2')+s[k:]
raw=new.encode();assert len(raw)<=524288 and new.count('theorem OMA.solution :')==1
(a.out/a.seeded.name).write_bytes(lzma.compress(raw,preset=7))
(a.out/'source.json').write_text(json.dumps(dict(source_bytes=len(raw),source_sha256=digest(raw),input_sha256=digest(src),waves=len(waves),visits=74055,blocks=len(blocks),max_block=max(n for *_,n in blocks),min_block=min(n for *_,n in blocks)),indent=2)+'\n')
(a.out/'blocks.json').write_text(json.dumps(blocks,separators=(',',':'))+'\n')
print((a.out/'source.json').read_text())
