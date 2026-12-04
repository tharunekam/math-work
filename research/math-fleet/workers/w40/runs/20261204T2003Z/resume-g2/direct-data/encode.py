"""Encode retained canonical clauses and their exact geometric rules as paired integers."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import argparse
import json
import re

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
POINTS=range(16)
def pack_rule(tag, points, flag=0):
    return tag + sum(p << (4*(i+1)) for i,p in enumerate(points)) + (flag<<28)
def wire(literals):
    return sum((2*abs(x)+int(x>0))<<(12*i) for i,x in enumerate(literals))
def decode_wire(w):
    raw=[(w>>(12*i))%4096 for i in range(4)]
    return [x//2 if x%2 else -(x//2) for x in raw if x]
def rules(n):
    for pts in combinations(POINTS,4):
        for slot in range(4):
            for bit in range(2):
                yield pack_rule(0,pts,slot+4*bit)
    for k,tag in [(5,1),(6,2)]:
        for pts in combinations(POINTS,k):
            yield pack_rule(tag,pts)
    for a,b in combinations(POINTS,2):
        inside=range(a+1,b)
        yield pack_rule(7,(a,b))
        yield pack_rule(8,(a,b))
        for x,y in combinations(inside,2):
            yield pack_rule(4,(a,x,y,b))
            yield pack_rule(5,(a,x,y,b))
        for x in inside:
            yield pack_rule(3,(a,x,b))
        for u,v,w in combinations(inside,3):
            yield pack_rule(6,(a,u,v,w,b))
    units=[((6,7,8),0),((7,8,9),0),((5,6,7),1),((8,9,10),1),
           ((12,13,14),int(n<=2)),((10,11,12) if n<=2 else (6,9,11),int(n%2==1))]
    for p,b in units:
        yield pack_rule(9,p,b)
def inputs():
    q=(ROOT/'cores/CoreBitmaps.lean').read_text()
    masks=[list(map(lambda x:int(x,16),re.findall(r'0x[0-9a-f]+',s))) for s in re.findall(r':= #\[(.*?)\]',q,re.S)]
    assert len(masks)==4
    direct={}
    case_hashes=[]
    for n,blocks in enumerate(masks,1):
        path=ROOT.parent/'sat/canonical-cases'/f'h{n}.cnf'
        rows=path.read_text().splitlines()[1:]
        geo=list(rules(n))
        assert len(geo)==len(rows)==35750
        restored=[];selected=[]
        for i,(r,line) in enumerate(zip(geo,rows)):
            values=list(map(int,line.split()))
            assert values.pop()==0 and 1<=len(values)<=4
            w=wire(values)
            assert decode_wire(w)==values
            if (blocks[i//256]>>(i%256))&1:
                ident=(i,r,w)
                direct[ident]=direct.get(ident,0)|(1<<(n-1))
                restored.append(' '.join(map(str,decode_wire(w)+[0])))
                selected.append(i)
        data=('p cnf 1040 '+str(len(restored))+'\n'+'\n'.join(restored)+'\n').encode()
        expected=json.loads((ROOT/'cores/receipts.json').read_bytes())['cases'][n-1]['canonical_order_subset_sha256']
        assert sha256(data).hexdigest()==expected
        case_hashes.append({'case':n,'count':len(restored),'cnf_sha256':expected})
    return sorted(direct.items()),case_hashes

def emit_table(name,values,width):
    blocks=[]
    for i in range(0,len(values),12):
        blocks.append(sum(v<<(width*j) for j,v in enumerate(values[i:i+12])))
    tables=[];names=[]
    for i in range(0,len(blocks),16):
        part=f'{name}p{i//16}'
        names.append(part)
        tables.append(f'private def {part} : Array Nat := #['+', '.join(hex(v) for v in blocks[i:i+16])+']')
    tables.append(f'def {name} : Array (Array Nat) := #['+', '.join(names)+']')
    return '\n'.join(tables)+'\n'

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('directory',type=Path)
    a=p.parse_args()
    a.directory.mkdir(parents=True,exist_ok=True)
    rows,cases=inputs()
    numeric=[w for (_,r,w),m in rows]
    records=[r for (_,r,w),m in rows]
    active=[m for (_,r,w),m in rows]
    src='import Init\nnamespace W40Data\n'
    src+='def get (t : Array (Array Nat)) (width i : Nat) : Nat :=\n  let pg := t[i/192]?.getD #[]\n  let block := pg[(i/12)%16]?.getD 0\n  (block >>> (width*(i%12))) &&& (2^width-1)\n'
    src+=emit_table('wires',numeric,48)+emit_table('records',records,32)+emit_table('cases',active,4)
    src+=f'def count := {len(rows)}\nend W40Data\n'
    (a.directory/'Data.lean').write_text(src)
    record={'format':'row i has 4 little-endian 12-bit literal slots, 32-bit tagged geometry record, 4-bit case membership', 'union_count':len(rows),'formulas':cases,'bytes':len(src.encode()),'sha256':sha256(src.encode()).hexdigest()}
    (a.directory/'data.json').write_text(json.dumps(record,indent=2)+'\n')
    with (a.directory/'rows.tsv').open('w') as f:
        for (i,r,w),m in rows: f.write(f'{i}\t{r}\t{w}\t{m}\n')
    print(json.dumps(record))
if __name__=='__main__':main()
