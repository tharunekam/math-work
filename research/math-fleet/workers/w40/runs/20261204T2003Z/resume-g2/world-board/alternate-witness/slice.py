"""Select a conflicting variable in each real world and backtrack its first-added facts."""
from array import array
import base64
from hashlib import sha256
import json
import lzma
import os
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
WORLD = HERE.parent
sys.path.insert(0, str(WORLD/"row-cache"))
import hosted
from sharing import share_visits

N = 17329
FULL = (1 << N) - 1
COLS = 2080
CAPPED = 65535
sys.set_int_max_str_digits(0)


def h(b):
    return sha256(b).hexdigest()


def emit(name, rank_list, rows, seed, output):
    board = seed.copy()
    for j in rank_list:
        row = rows[j]
        falsities = [board[l ^ 1] for l in row]
        for pos, lit in enumerate(row):
            mask = FULL
            for k, other in enumerate(falsities):
                if k != pos:
                    mask &= other
            board[lit] |= mask
    closed = 0
    for v in range(0, COLS, 2):
        closed |= board[v] & board[v + 1]
    assert closed == FULL, (name, closed.bit_count())
    return closed.bit_count()


def force(row, board, active):
    f = [board[lit^1] for lit in row]
    if len(f) == 1:
        return (active,)
    if len(f) == 2:
        a,b = f
        return (b & active, a & active)
    if len(f) == 3:
        a,b,c = f
        return (b & c & active, a & c & active, a & b & active)
    a,b,c,d = f
    return (b & c & d & active, a & c & d & active, a & b & d & active, a & b & c & active)


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def pick_conflicts(rows, seed, tape, window):
    # Non-seed entries receive a strictly forward-derived tree cost at their first producer.
    # All directions of a row read the same snapshot. Unset costs are never read on a
    # selected world because its antecedents necessarily appeared in an earlier visit.
    costs = [array('H', [0]) * N for _ in seed]
    depths = [bytearray(N) for _ in seed]
    board = seed.copy()
    assert not any(board[j] & board[j+1] for j in range(0,COLS,2))
    first = [-1] * N
    best = {k:[None]*N for k in ('tree', 'depth', 'reuse')}
    seen = {k:[-1]*N for k in best}
    reachable = FULL
    fresh_worlds = FULL
    expiry = {}
    history = []
    counters = dict(world_facts=0, conflict_candidates=0)
    for pos, j in enumerate(tape):
        reachable &= ~expiry.pop(pos, 0)
        if not reachable:
            break
        row = rows[j]
        additions = [(i,mask & ~board[lit]) for i,(lit,mask) in enumerate(zip(row,force(row,board,reachable)))]
        additions = [(i,mask) for i,mask in additions if mask]
        if not additions:
            continue
        history.append((pos,j,additions))
        for i, mask in additions:
            lit = row[i]
            readers = [costs[x^1] for k,x in enumerate(row) if k != i]
            paths = [depths[x^1] for k,x in enumerate(row) if k != i]
            dst, height = costs[lit],depths[lit]
            counters['world_facts'] += mask.bit_count()
            for w in indices(mask):
                dst[w] = min(CAPPED, 1+sum(a[w] for a in readers))
                height[w] = min(255, 1+max((a[w] for a in paths),default=0))
        for i,mask in additions:
            board[row[i]] |= mask
        for i,mask in additions:
            lit = row[i]
            conflicts = mask & board[lit^1]
            counters['conflict_candidates'] += conflicts.bit_count()
            earliest = conflicts & fresh_worlds
            if earliest:
                fresh_worlds ^= earliest
                expiry[pos+window+1] = expiry.get(pos+window+1,0) | earliest
                for w in indices(earliest):
                    first[w] = lit//2
            freq = conflicts.bit_count()
            a,b = costs[lit],costs[lit^1]
            x,y = depths[lit],depths[lit^1]
            for w in indices(conflicts):
                c,d = a[w]+b[w],max(x[w],y[w])
                for key,score in [('tree',(c,d,pos,lit)),('depth',(d,c,pos,lit)),('reuse',(c.bit_length(),-freq,c,d,pos,lit))]:
                    if best[key][w] is None or score < best[key][w]:
                        best[key][w]=score
                        seen[key][w]=lit//2
    assert not fresh_worlds
    seen['first'] = first
    return history,seen,counters


def trace(rows, seed, tape, history, witnesses):
    need = [0]*COLS
    for w,v in enumerate(witnesses):
        assert 0 <= v < COLS//2
        need[2*v] |= 1<<w
        need[2*v+1] |= 1<<w
    want = need.copy()
    keep = []
    for pos,j,added in reversed(history):
        row = rows[j]
        sources = []
        for i,new in added:
            l = row[i]
            take = need[l] & new
            if take:
                need[l] ^= take
                sources.append((i,take))
        if sources:
            keep.append(pos)
            for i,take in sources:
                for n,x in enumerate(row):
                    if n!=i:
                        need[x^1] |= take
    assert all(n & ~s == 0 for n,s in zip(need,seed,strict=True))
    keep.reverse()
    # Independently replay each selected sign-pair, using only retained visits.
    now = seed.copy()
    for pos in keep:
        c=rows[tape[pos]]
        f=force(c,now,FULL)
        for l,m in zip(c,f,strict=True):
            now[l] |= m
    assert all(w & ~v == 0 for w,v in zip(want,now,strict=True))
    return [tape[k] for k in keep],sum(m.bit_count() for m in need)


def run():
    stage,out,lean = Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(),str(Path(sys.argv[3]).resolve())
    stage.mkdir(parents=True,exist_ok=True)
    out.mkdir(parents=True,exist_ok=True)
    assert subprocess.check_output([lean,'--version'],text=True).strip()==hosted.VERSION
    hosted.restore(stage)
    source = lzma.decompress(next((WORLD/'retimed-global').glob('*.lean.xz')).read_bytes())
    assert len(source)==402827 and h(source)==hosted.SOURCE
    s=source.decode()
    start=s.index("namespace W40RiceTape\n")
    end=s.index("end W40RiceTape",start)+len("end W40RiceTape")
    env=dict(os.environ,LEAN_PATH=str(stage))
    def call(args,capture=None):
        p=subprocess.run([lean,'-j1','-DElab.async=false','-s','131072',*args],cwd=stage,env=env,stdout=capture,check=True)
    (stage/'Physical.lean').write_text('import Common\n'+s[start:end]+'\n')
    call(['-o','Physical.olean','Physical.lean'])
    groups=next(l for l in (WORLD/'retimed-global'/'Native.lean').read_text().splitlines() if l.startswith('def groups '))
    ext='''import Physical
import DisjointInitial
open W40PackedBoard
'''+groups+'''
def main : IO Unit := do
  for j in List.range 8779 do
    IO.println s!"r {j} {(W40Joint.read j).map W40MaskTrie.key}"
  for i in List.range 2080 do
    IO.println s!"b {i} {W40MaskTrie.get W40DisjointInitial.normalized.bits i}"
  for (p,k) in groups do
    IO.println s!"t {p} {W40RiceTape.span p k}"
'''
    (stage/'Extract.lean').write_text(ext);(out/'Extract.lean').write_text(ext)
    with (stage/'data.txt').open('w') as f:call(['--run','Extract.lean'],f)
    rows=[];seed=[];tape=[];boundaries=[]
    for line in (stage/'data.txt').read_text().splitlines():
        kind, n, s = line.split(' ',2)
        if kind=='r':
            assert int(n)==len(rows)
            row=tuple(json.loads(s))
            assert 1<=len(row)<=4 and len(set(row))==len(row) and all(0<=l<COLS for l in row)
            rows.append(row)
        elif kind=='b':
            assert int(n)==len(seed)
            seed.append(int(s))
        else:
            assert kind=='t'
            page=json.loads(s);boundaries.append(len(page));tape.extend(page)
    expected='1d8daabb007c925c6d564d64ed7d96f4e9d24694292d4deb189b7c7ba85549f5'
    assert h('\n'.join(map(hex,seed)).encode())==expected
    assert (len(rows),len(seed),len(set(tape)),len(tape),len(boundaries))==(8779,2080,8779,52664,260)
    shrunk=out/'schedule-ranks.txt.xz'
    encode=lambda tape:(' '.join(map(str,tape))+'\n').encode()
    report=dict(lean=hosted.VERSION,source_sha256=hosted.SOURCE,seed_object_sha256=hosted.SEED,common_object_sha256=hosted.COMMON,
        initial_seed_columns_sha256=expected,input_extract_sha256=h((stage/'data.txt').read_bytes()),
        initial_rank_tape_sha256=h(encode(tape)),original_worlds=N,initial_visits=len(tape),variants=[])
    original=tape
    mask_raw=(HERE/'hosted-47474547520-keep-bits.xz').read_bytes()
    assert h(mask_raw)=='e0c9e0924e4468185dfe150c9b5c9c069906f823c2fc5011bd0f0e0c0f31c97b'
    kept=int.from_bytes(lzma.decompress(mask_raw),'little')
    tape=[j for i,j in enumerate(original) if kept & (1<<i)]
    assert h(encode(tape))=='2cb0dbb6c82a134ea3a5b3b15a13f7c3359f4b71a614afb6330aca0fa2fca084'
    for iteration,window in enumerate([1500,5000,2500]):
        t=time.monotonic()
        history,witnesses,counts=pick_conflicts(rows,seed,tape,window)
        coordinated,meta=share_visits(rows,seed,tape,history,witnesses,window)
        witnesses['shared']=coordinated
        variants=[]
        for strategy,chosen in witnesses.items():
            reduced,seed_demands=trace(rows,seed,tape,history,chosen)
            if strategy=='shared':assert meta['predicted']==len(reduced)
            closed=emit(strategy,reduced,rows,seed,out)
            r=dict(strategy=strategy,retained=len(reduced),closed=closed,seed_demands=seed_demands,
                changed_witnesses=sum(a!=b for a,b in zip(chosen,witnesses['first'])),sha256=h(encode(reduced)))
            print('VARIANT',iteration,r,flush=True);variants.append((reduced,r))
        best,br=min(variants,key=lambda v:len(v[0]))
        report['variants'].append(dict(round=iteration,window=window,input=len(tape),history=len(history),
            **counts,sharing=meta,elapsed=round(time.monotonic()-t,3),outcomes=[r for _,r in variants],best=br))
        (out/'replay.json').write_text(json.dumps(report,indent=2)+'\n')
        # Window 4000 can expose an alternate even if the narrow window reaches a fixed point.
        tape=best
        shrunk.write_bytes(lzma.compress(encode(best)))
        if iteration>=1 and report['variants'][-1]['input']==len(tape):
            break
    assert len(tape)<=len(original)
    # Separate execution through Lean's original W40PackedBoard.sweep and conflicts.
    checker='''import DisjointInitial
open W40PackedBoard
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected rank file")
  let content ← IO.FS.readFile file
  let ranks := ((content.trimAscii.toString).splitOn " ").map String.toNat!
  let mask : Nat := (1 <<< 17329)-1
  let mut b := W40DisjointInitial.normalized
  for j in ranks do
    b := sweep [W40Joint.read j] mask b
  unless (conflicts b 1040 &&& mask) == mask do throw (IO.userError "original worlds still open")
  IO.println s!"W40PhysicalReplay closed=17329 visits={ranks.length}"
'''
    (stage/'Recheck.lean').write_text(checker);(out/'Recheck.lean').write_text(checker)
    (stage/'ranks.txt').write_bytes(encode(tape))
    with (out/'lean-replay.log').open('w') as f:call(['--run','Recheck.lean','ranks.txt'],f)
    log=(out/'lean-replay.log').read_text().strip()
    assert log==f'W40PhysicalReplay closed=17329 visits={len(tape)}',log
    report.update(retained=len(tape),difference=len(original)-len(tape),raw_sha256=h(encode(tape)),
        archive_sha256=h(shrunk.read_bytes()),archive_bytes=shrunk.stat().st_size,compiled_lean_replay=log)
    (out/'replay.json').write_text(json.dumps(report,indent=2)+'\n')
    print('W40_SLICE_REPORT '+json.dumps(report,separators=(',',':')),flush=True)
    if len(tape)<len(original):
        # A bit vector relative to the original schedule is the smallest reproducible receipt.
        bits=0;j=0
        for pos,x in enumerate(original):
            if j<len(tape) and x==tape[j]:
                bits|=1<<pos;j+=1
        assert j==len(tape)
        payload=lzma.compress(bits.to_bytes((len(original)+7)//8,'little'))
        (out/'keep-bits.xz').write_bytes(payload)
        print('W40_SLICE_BITS '+base64.b64encode(payload).decode(),flush=True)


if __name__=='__main__':
    run()
