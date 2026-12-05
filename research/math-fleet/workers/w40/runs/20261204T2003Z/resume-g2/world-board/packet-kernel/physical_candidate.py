"""Assemble and lint the packed 147-stage candidate, then check exactly its first three kernel transitions."""
from io import BytesIO
import json
import lzma
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from zipfile import ZipFile

HERE=Path(__file__).resolve().parent
WORLD=HERE.parent
sys.path.insert(0,str(WORLD/'alternate-witness'))
from physical import materialize,encode
from retime import chunks
from slice import h,hosted

PROBLEM='Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1'
TARGET='OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1'
ARCHIVE=15914246810
ARCHIVE_PIN='30df53e5f99cfaace845d31f45cdb11d759383da28ca5cbdb5ade83f38a10ca9'
OPTS='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 100000000 in\n'

CARRY='''namespace W40WaveTape
open W40PackedBoard W40SharedWorlds W40SharedGeometry W40Joint

abbrev State (rs : List Region) := {t : W40PacketBoard.Trie // ∀ (v : Nat → Bool) (r : Nat),
  AllFit v r 0 rs → (∀ j, modelsClause v (read j)) → r < W40PacketBoard.room → W40PacketBoard.Sound v r t}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def packedInitial : {t : W40PacketBoard.Trie // W40PacketBoard.seedFrom W40DisjointInitial.normalized = t} := by
  refine ⟨?v,?e⟩
  case e => conv => lhs; reduce

set_option maxRecDepth 16384 in
def initial : State members := ⟨packedInitial.val, by
  intro v r fit _ inside
  rw [←packedInitial.property]
  exact W40PacketBoard.seedFrom_sound inside (W40DisjointInitial.good v r fit)⟩

def mask := (1 <<< 17329)-1

def advance {rs : List Region} (old : State rs) (page length : Nat)
    (new : {t : W40PacketBoard.Trie // W40PacketBoard.sweep 5 ((W40RiceTape.span page length).map read) old.val = t}) :
    State rs := ⟨new.val, by
    intro v r fits rows inside
    rw [←new.property]
    apply W40PacketBoard.sweep_sound inside _ _ (old.property v r fits rows inside)
    intro c hc
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
    exact rows j⟩

'''


def once(s,old,new):
    if s.count(old)!=1:raise ValueError('expected exactly one '+old[:70])
    return s.replace(old,new)


def assemble(base):
    p=base.index('namespace W40TrieFastSweep\n')
    q=base.index('private theorem bit_live',p)
    pure=lambda path:'\n'.join(l for l in path.read_text().splitlines() if not l.startswith(('import ','#print axioms ')))+'\n'
    src=base[:p]+pure(HERE/'PacketBoard.lean')+'\n'+pure(HERE/'PacketSound.lean')+'\n'+CARRY+base[q:]
    src=src.replace('conflicts last.val 1040','W40PacketBoard.packedConflicts last.val 1040')
    src=once(src,'  have clear := conflicts_clear (last.property v r fit rows) 1040\n  have below : r < 17329 := by omega',
        '  have below : r < 17329 := by omega\n  have clear := W40PacketBoard.conflicts_clear (count := 1040) (last.property v r fit rows below)')
    src=once(src,'def closed := (conflicts W40WaveTape.b147.val 1040','def closed := (W40PacketBoard.packedConflicts W40WaveTape.b147.val 1040')
    assert 'W40TrieFastSweep' not in src and src.count('theorem OMA.solution : '+TARGET)==1
    assert re.findall(r'^def b(\d+) := advance ',src,re.M)==[str(i) for i in range(1,148)]
    return src


def main():
    stage,out,_,_,original,seed_digest,_=materialize()
    lean=str(Path(sys.argv[3]).resolve());env=dict(os.environ,LEAN_PATH=str(stage))
    endpoint=f'repos/tharunekam/math-work/actions/artifacts/{ARCHIVE}'
    artifact=json.loads(subprocess.check_output(['gh','api',endpoint]))
    assert artifact['workflow_run']['id']==47476257812 and artifact['workflow_run']['head_sha']=='90312c97f2638d351bf33bbb288264325ba8396c'
    assert artifact['digest']=='sha256:'+ARCHIVE_PIN
    raw=subprocess.check_output(['gh','api',endpoint+'/zip'])
    assert h(raw)==ARCHIVE_PIN and len(raw)==artifact['size_in_bytes']
    with ZipFile(BytesIO(raw)) as z:
        base=z.read(PROBLEM+'.lean');meta=json.loads(z.read(PROBLEM+'.json'))
    assert h(base)==meta['source_sha256'] and meta['visits']==35161
    src=assemble(base.decode());serialized=src.encode();packed=lzma.compress(serialized)
    (out/(PROBLEM+'.lean')).write_bytes(serialized)
    (out/(PROBLEM+'.lean.xz')).write_bytes(packed)
    upstream=Path('upstream').resolve();dst=upstream/'proofs'/(PROBLEM+'.lean');dst.parent.mkdir(exist_ok=True)
    dst.write_bytes(serialized)
    pin=subprocess.check_output(['git','rev-parse','HEAD'],cwd=upstream,text=True).strip()
    assert pin=='08673a086d873c7356819d670227d6bc3c7516d8'
    lm=subprocess.run([sys.executable,'-I','tools/lint.py','proofs/'+dst.name,'data/catalog.json'],cwd=upstream,capture_output=True,text=True)
    print(lm.stdout,lm.stderr,flush=True)
    lint=json.loads(lm.stdout)
    assert lm.returncode==0 and lint['ok'] and lint['target']==TARGET and lint['theorem']=='OMA.solution'
    records=[]
    def build(name,body,args=None,wait=150):
        (stage/(name+'.lean')).write_text(body);(out/(name+'.lean')).write_text(body)
        cmd=[lean,'-j1','-DElab.async=false','-s','131072',*(['-o',name+'.olean',name+'.lean'] if args is None else ['--run',name+'.lean',*args])]
        t=time.monotonic();run=subprocess.run(cmd,cwd=stage,env=env,timeout=wait,capture_output=True,text=True)
        rec=dict(module=name,source_sha256=h(body.encode()),seconds=round(time.monotonic()-t,3),command=cmd,
            exit=run.returncode,stdout=run.stdout,stderr=run.stderr)
        if not run.returncode and args is None:rec['olean_sha256']=h((stage/(name+'.olean')).read_bytes())
        records.append(rec);print('PACKED_PHYSICAL',name,rec['seconds'],run.stdout,run.stderr,flush=True)
        if run.returncode or run.stderr or 'warning:' in run.stdout or 'sorryAx' in run.stdout:raise ValueError(name)
        return rec
    a=src.index('namespace W40DisjointInitial\n');b=src.index('end W40DisjointInitial\n',a)+len('end W40DisjointInitial\n')
    build('DisjointInitial','import Joined0x1899\n'+src[a:b]+'#print axioms W40DisjointInitial.good\n')
    cut=src.index(OPTS+'def b4 :=',b)
    core='import DisjointInitial\n'+src[b:cut]+'end W40WaveTape\n#print axioms W40WaveTape.b3\n#print axioms W40WaveTape.result\n'
    build('PackedPhysical',core)
    maskdata=(WORLD/'alternate-witness'/'hosted-47475520662-keep-bits.xz').read_bytes()
    keep=int.from_bytes(lzma.decompress(maskdata),'little');ranks=[j for i,j in enumerate(original) if keep&(1<<i)]
    assert h(encode(ranks))=='915f89002b82437435cccf451de81d9bfe757b16896cc72b395b7102903d0645'
    (stage/'ranks.txt').write_bytes(encode(ranks))
    native='''import PackedPhysical
open W40PacketBoard
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected ranks")
  let raw ← IO.FS.readFile file
  let expected := (raw.trimAscii.toString.splitOn " ").map String.toNat!
  let actual := (List.range 147).flatMap (fun i => W40RiceTape.span i 1)
  unless actual == expected do throw (IO.userError "rank stream changed")
  let mut st := W40WaveTape.initial.val
  for i in List.range 147 do
    st := sweep 5 ((W40RiceTape.span i 1).map W40Joint.read) st
  unless (packedConflicts st 1040 &&& W40WaveTape.mask) == W40WaveTape.mask do throw (IO.userError "missing world")
  IO.println s!"pieces=147 visits={actual.length} closed=17329 packet_width=32"
'''
    run=build('PackedPhysicalReplay',native,['ranks.txt'])
    assert run['stdout'].strip()=='pieces=147 visits=35161 closed=17329 packet_width=32'
    information=dict(source_bytes=len(serialized),source_sha256=h(serialized),xz_bytes=len(packed),xz_sha256=h(packed),
        base_source_sha256=h(base),base_artifact=ARCHIVE,base_artifact_sha256=ARCHIVE_PIN,upstream=pin,lint=lint,
        worlds=17329,visits=len(ranks),physical_stages=147,physical_kernel_stages=3,rank_sha256=h(encode(ranks)),
        seed_columns_sha256=seed_digest,records=records,official_complete=False)
    (out/'packed-physical.json').write_text(json.dumps(information,indent=2)+'\n')
    print('W40_PACKED_PHYSICAL '+json.dumps(information,separators=(',',':')),flush=True)
    chunks('W40_PACKED_SOURCE',packed)


if __name__=='__main__':
    main()
