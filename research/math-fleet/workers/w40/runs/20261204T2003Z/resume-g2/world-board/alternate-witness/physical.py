"""Load the exact original object family, geometric rows, physical ranks, and seed for witness repair."""
from pathlib import Path
import json
import lzma
import os
import subprocess
import sys

from slice import COLS, HERE, WORLD, h, hosted


def encode(tape):
    return (' '.join(map(str,tape))+'\n').encode()


def materialize():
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
    return stage,out,rows,seed,tape,expected,call


def lean_recheck(stage,out,call,tape):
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
    return log
