"""Materialize a full intermediate directed board and benchmark its next 128 geometric row visits."""
import argparse,hashlib,json,lzma
from pathlib import Path
from slice_directions import addr,outputs

def prepare(args):
    src=args.out;src.mkdir(exist_ok=True,parents=True)
    worlds=args.worlds.read_text().splitlines();limit=(1<<len(worlds))-1
    cs=[tuple(addr(int(x)) for x in line.split()[:-1]) for line in args.cnf.read_text().splitlines() if line and line[0] not in 'cp']
    schedule=json.loads(lzma.decompress(args.plan.read_bytes()))[0]
    directions=json.loads(lzma.decompress(args.directions.read_bytes()))
    ops=[(r,d) for sw,dw in zip(schedule,directions,strict=True) for r,d in zip(sw,dw,strict=True)]
    ids=sorted(set(r for r,_ in ops));rank={r:i for i,r in enumerate(ids)}
    b=[0]*2080
    for i,f in enumerate(worlds):
        for x in f.split()[1:]:b[addr(int(x))]|=1<<i
    for i,d in ops[:args.at]:
        cls=cs[i];bits=outputs(cls,b,limit)
        for t,(x,v) in enumerate(zip(cls,bits,strict=True)):
            if d&(1<<t):b[x]|=v
    (src/"signed-masks.txt.xz").write_bytes(lzma.compress(("\n".join(map(hex,b))+"\n").encode()))
    seg=ops[args.at:args.at+args.count]
    lines=['import Data','import FixedRows','namespace W40Mid','open W40MaskTrie W40PackedBoard W40Joint']
    def encode(nodes,depth,path):
        if not nodes:return '(.empty)'
        val=nodes.pop(0,0);left={};right={}
        for k,m in nodes.items():(left if (k-1)%2==0 else right)[(k-1)//2]=m
        a=encode(left,depth+1,path+'a');b=encode(right,depth+1,path+'b')
        term=f'(.node {val:#x} {a} {b})'
        if depth%3==0:lines.append(f'def {path} : Trie := {term}');return path
        return term
    root=encode({k:m for k,m in enumerate(b) if m},0,'initial')
    packed=[(rank[r]<<4)+d for r,d in seg]
    rows=','.join(map(str,packed))
    lines+=['def board : Board := ⟨17329,'+root+'⟩','def ops : List Nat := ['+rows+']','def mask := (1 <<< 17329)-1',
        'def fixed (state : Board) (op : Nat) := W40FixedRows.runRow state mask (op%16) (read (op/16))',
        'def generic (state : Board) (op : Nat) := W40Directed.visit state mask [] (read (op/16)) (op%16) state',
        'def full (state : Board) (op : Nat) := W40PackedBoard.visit state mask [] (read (op/16)) state','end W40Mid']
    (src/'Mid.lean').write_text('\n'.join(lines)+'\n')
    for variant in ('fixed','generic','full'):
        title='Mid'+variant.capitalize()
        (src/(title+'.lean')).write_text(f'''import Mid
namespace {title}
open W40Mid W40PackedBoard
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def normalized : {{b : Board // ops.foldl {variant} board = b}} := by
  refine ⟨?value, ?equal⟩
  case equal => conv => lhs; reduce
theorem checked : ops.foldl {variant} board = normalized.val := normalized.property
end {title}
#print axioms {title}.checked
''')
    sha=lambda x:hashlib.sha256(x).hexdigest()
    out={'all_worlds':len(worlds),'total_visits':len(ops),'starting_visit':args.at,'tested_visits':len(seg),'all_positions':sum(len(cs[i]) for i,_ in seg),'selected_positions':sum(d.bit_count() for _,d in seg),'packed_steps_sha256':sha(rows.encode()),'board_columns':sum(bool(x) for x in b),'total_set_bits':sum(x.bit_count() for x in b),'source_sha256':sha((src/'Mid.lean').read_bytes()),'source_bytes':(src/'Mid.lean').stat().st_size}
    (src/'source.json').write_text(json.dumps(out,indent=2)+'\n');print(out,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for n in ('cnf','worlds','plan','directions','out'):p.add_argument(n,type=Path)
    p.add_argument('--at',type=int,default=36000);p.add_argument('--count',type=int,default=128)
    prepare(p.parse_args())
