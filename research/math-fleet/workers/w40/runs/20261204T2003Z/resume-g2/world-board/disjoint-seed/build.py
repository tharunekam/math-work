"""Check a balanced seed from disjoint W40 reflected-pair intervals with ordinary Lean."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import time


HERE = Path(__file__).resolve().parent
HEADER = '''namespace {name}
open W40DisjointSeed W40TrieSeed W40PackedBoard W40SharedWorlds
set_option maxRecDepth 100000
set_option maxHeartbeats 80000000
'''
CACHE = '''(by
  refine ⟨?value, ?same⟩
  case same => conv => lhs; reduce)'''
WIDTH = 17329


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def measure(module, src, work, lean, version, common):
    srcpath = work / (module + '.lean')
    obj = work / (module + '.olean')
    result = work / (module + '.json')
    source_hash = sha256(src.encode()).hexdigest()
    if result.exists() and obj.exists() and srcpath.exists():
        prev = json.loads(result.read_text())
        if (prev['source_sha256'] == source_hash == digest(srcpath) and prev['common_sha256'] == common
                and prev['lean_version'] == version and prev['exit_code'] == 0 and digest(obj) == prev['olean_sha256']):
            return prev
    srcpath.write_text(src)
    cmd = [lean, '-j1', '-DElab.async=false', '-s', '131072', '-o', obj.name, srcpath.name]
    start = time.monotonic()
    proc = subprocess.run(cmd, cwd=work, env=dict(os.environ, LEAN_PATH=str(work)), capture_output=True, text=True)
    row = {'module': module,'command':cmd,'exit_code':proc.returncode,'stdout':proc.stdout,'stderr':proc.stderr,
           'elapsed_seconds':round(time.monotonic()-start,3),'source_sha256':source_hash,
           'lean_version':version,'common_sha256':common}
    if proc.returncode == 0:
        row.update(olean_bytes=obj.stat().st_size, olean_sha256=digest(obj))
    result.write_text(json.dumps(row, indent=2) + '\n')
    if proc.returncode or proc.stderr or 'warning:' in proc.stdout or 'sorryAx' in proc.stdout:
        raise ValueError(f'{module} failed; see {result}')
    return row


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('work',type=Path,help='Contains the target candidate Common.olean')
    parser.add_argument('trees',type=Path,help='One original labelled preorder binary tree per line')
    parser.add_argument('--lean',default='lean')
    parser.add_argument('--group',default=32,type=int)
    parser.add_argument('--jobs',default=1,type=int)
    parser.add_argument('--render-only', action='store_true',help='Only write the complete source manifest')
    args=parser.parse_args()
    work=args.work.resolve()
    common=digest(work/'Common.olean')
    version=subprocess.check_output([args.lean,'--version'],text=True).strip()
    def build(arg):
        module,src=arg
        if args.render_only:
            path=work/(module+'.lean');path.write_text(src)
            return {'module':module,'source_sha256':digest(path),'render_only':True}
        row=measure(module,src,work,args.lean,version,common)
        print(f"{module} {row['elapsed_seconds']} {row['olean_bytes']}",flush=True)
        return row
    records=[]
    for m,p in [('Union',HERE.parent/'retimed-global/Union.lean'),('SeedChunks',HERE.parent/'trie/SeedChunks.lean'),
                ('Intervals',HERE/'Intervals.lean')]:
        records.append(build((m,p.read_text())))
    counts=[sum(x=='0'for x in line.split()[4:])for line in args.trees.read_text().splitlines()]
    if len(counts)!=1899 or sum(counts)!=WIDTH:
        raise ValueError('Wrong reflected-pair splitting forest')
    fragments=[]
    pending=[]
    base=0
    for start in range(0,len(counts),args.group):
        group=counts[start:start+args.group];n=len(group);span=sum(group);m=f'Disjoint{start}x{n}'
        src='import Intervals\n'+HEADER.format(name=m)
        src+=f'def chunk : Piece {start} {n} {base} {span} := independently {start} {n} {base} {span} {WIDTH} (by decide +kernel) {CACHE}\n'
        src+=f'end {m}\n#print axioms {m}.chunk\n'
        fragments.append((m,start,n,base,span));pending.append((m,src));base+=span
    progress=work/'progress.json'
    def save():
        progress.write_text(json.dumps({'group':args.group,'width':WIDTH,'results':records},indent=2)+'\n')
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for row in pool.map(build,pending):
            records.append(row);save()
        while len(fragments)>1:
            upper=[];todo=[];it=iter(fragments)
            for left in it:
                right=next(it,None)
                if right is None:
                    upper.append(left);break
                a,i,n,b,s=left;c,j,k,off,t=right
                assert i+n==j and b+s==off
                m=f'Joined{i}x{n+k}'
                src=f'import {a}\nimport {c}\n'+HEADER.format(name=m)
                src+=f'def chunk : Piece {i} {n+k} {b} {s+t} := combine {WIDTH} {a}.chunk {c}.chunk {CACHE}\n'
                src+=f'end {m}\n#print axioms {m}.chunk\n'
                upper.append((m,i,n+k,b,s+t));todo.append((m,src))
            for row in pool.map(build,todo):
                records.append(row);save()
            fragments=upper
    root=fragments[0][0]
    src=f'import {root}\n'+'''namespace W40DisjointInitial
open W40Joint W40PackedBoard W40SharedWorlds W40DisjointSeed
private theorem span_full {n k : Nat} (p : Piece 0 n 0 k) : size ((List.range n).map regionAt) = k := by
  simpa only [W40TrieSeed.slice,Nat.zero_add] using p.span_eq
'''+f'theorem width : size members = 17329 := span_full {root}.chunk\n'+f'def normalized : Board := {root}.chunk.board\n'+f'''theorem good (v : Nat → Bool) (r : Nat) (fit : AllFit v r 0 ((List.range 1899).map regionAt)) :
    Good v r normalized := all_good {root}.chunk v r fit
end W40DisjointInitial
#print axioms W40DisjointInitial.good
'''
    records.append(build(('DisjointInitial',src)));save()


if __name__ == '__main__':
    main()
