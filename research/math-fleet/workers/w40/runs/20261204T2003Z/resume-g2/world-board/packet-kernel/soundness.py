"""Compile the packet invariants and replay the complete fixed 35,161-visit numeric certificate."""
import json
import lzma
import os
from pathlib import Path
import subprocess
import sys
import time

HERE=Path(__file__).resolve().parent
WORLD=HERE.parent
sys.path.insert(0,str(WORLD/'alternate-witness'))
from physical import materialize,encode
from slice import h,hosted


def main():
    stage,out,_,_,original,sd,_=materialize()
    lean=str(Path(sys.argv[3]).resolve())
    env=dict(os.environ,LEAN_PATH=str(stage))
    src=lzma.decompress(next((WORLD/'specialized-certificate').glob('*.lean.xz')).read_bytes())
    assert h(src)=='c242bbbc4254b85e591c7d1d316b39109284c13874bd11f4ffd99f70abe29cfb'
    txt=src.decode();i=txt.index('namespace W40TrieUpdate\n');j=txt.index('end W40TrieFastSweep',i)+len('end W40TrieFastSweep')
    records=[]
    def build(name,text,args=None):
        path=stage/(name+'.lean');path.write_text(text);(out/path.name).write_text(text)
        cmd=[lean,'-j1','-DElab.async=false','-s','131072',*(['-o',name+'.olean',path.name] if args is None else ['--run',path.name,*args])]
        t=time.monotonic();p=subprocess.run(cmd,cwd=stage,env=env,timeout=120,capture_output=True,text=True)
        item=dict(module=name,source_sha256=h(text.encode()),exit=p.returncode,stdout=p.stdout,stderr=p.stderr,
                  seconds=round(time.monotonic()-t,3),command=cmd)
        if args is None and not p.returncode:
            obj=stage/(name+'.olean');item.update(olean_bytes=obj.stat().st_size,olean_sha256=h(obj.read_bytes()))
        records.append(item);(out/'packet-soundness.json').write_text(json.dumps(records,indent=2)+'\n')
        print('PACKET_SOUND_CHECK',name,item['seconds'],p.returncode,flush=True)
        print(p.stdout,flush=True);print(p.stderr,flush=True)
        if p.returncode or p.stderr or 'warning:' in p.stdout or 'sorryAx' in p.stdout:raise RuntimeError(name)
        return item
    build('PhysicalFast','import Common\n'+txt[i:j]+'\n')
    build('PacketBoard',(HERE/'PacketBoard.lean').read_text())
    build('PacketSound',(HERE/'PacketSound.lean').read_text())
    b=(WORLD/'alternate-witness'/'hosted-47475520662-keep-bits.xz').read_bytes()
    assert h(b)=='03696d90c4e45d8b1c8562c51f487c67d9d749ab003557478a459ccfd0f7ed8e'
    mask=int.from_bytes(lzma.decompress(b),'little')
    ranks=[j for i,j in enumerate(original) if mask&(1<<i)]
    assert h(encode(ranks))=='915f89002b82437435cccf451de81d9bfe757b16896cc72b395b7102903d0645'
    (stage/'ranks.txt').write_bytes(encode(ranks))
    seed='''import PacketSound
import DisjointInitial
namespace W40PackedActual
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def base : {t : W40PacketBoard.Trie // W40PacketBoard.seedFrom W40DisjointInitial.normalized = t} := by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem same : W40PacketBoard.agrees 5 base.val W40DisjointInitial.normalized = true := by decide +kernel
end W40PackedActual
#print axioms W40PackedActual.same
'''
    build('PacketActualSeed',seed)
    replay='''import PacketActualSeed
open W40PacketBoard
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected ranks")
  let raw ← IO.FS.readFile file
  let ranks := (raw.trimAscii.toString.splitOn " ").map String.toNat!
  let mut packed := W40PackedActual.base.val
  for j in ranks do packed := row 5 31 packed (W40Joint.read j)
  unless (packedConflicts packed 1040 &&& activeMask) == activeMask do
    throw (IO.userError "geometric conflict missing")
  IO.println s!"closed=17329 rows={ranks.length} packet_width=32"
'''
    run=build('ReplayPacked',replay,['ranks.txt'])
    assert run['stdout'].strip()=='closed=17329 rows=35161 packet_width=32'
    print('W40_PACKET_SOUND '+json.dumps(dict(records=records,seed_sha256=sd,ranks_sha256=h(encode(ranks))),separators=(',',':')),flush=True)


if __name__=='__main__':
    main()
