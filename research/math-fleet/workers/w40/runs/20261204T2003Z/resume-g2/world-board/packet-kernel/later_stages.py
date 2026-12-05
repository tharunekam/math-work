"""Profile equal whole-board kernel transitions on three reconstructed late physical states."""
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

OPTIONS='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 100000000 in\n'
ANCHORS=[7200,16800,30000]


def main():
    stage,out,_,_,original,seed_digest,_=materialize()
    lean=str(Path(sys.argv[3]).resolve());env=dict(os.environ,LEAN_PATH=str(stage))
    raw=(WORLD/'alternate-witness'/'hosted-47475520662-keep-bits.xz').read_bytes()
    keep=int.from_bytes(lzma.decompress(raw),'little')
    tape=[j for i,j in enumerate(original) if keep&(1<<i)]
    assert len(tape)==35161 and h(encode(tape))=='915f89002b82437435cccf451de81d9bfe757b16896cc72b395b7102903d0645'
    (stage/'ranks.txt').write_bytes(encode(tape))
    physical=lzma.decompress(next((WORLD/'specialized-certificate').glob('*.lean.xz')).read_bytes())
    assert h(physical)=='c242bbbc4254b85e591c7d1d316b39109284c13874bd11f4ffd99f70abe29cfb'
    txt=physical.decode();a=txt.index('namespace W40TrieUpdate\n');b=txt.index('end W40TrieFastSweep',a)+len('end W40TrieFastSweep')
    records=[]
    def check(n,s,archive=True):
        fn=stage/(n+'.lean');fn.write_text(s)
        if archive:(out/fn.name).write_text(s)
        cmd=[lean,'-j1','-DElab.async=false','-s','131072','-o',n+'.olean',fn.name]
        start=time.monotonic();p=subprocess.run(cmd,cwd=stage,env=env,timeout=95,text=True,capture_output=True)
        rec=dict(name=n,source_sha256=h(s.encode()),command=cmd,source_bytes=fn.stat().st_size,exit=p.returncode,
                 seconds=round(time.monotonic()-start,3),stdout=p.stdout,stderr=p.stderr)
        if not p.returncode:rec['olean_sha256']=h((stage/(n+'.olean')).read_bytes())
        records.append(rec);(out/'kernel-builds.json').write_text(json.dumps(records,indent=2)+'\n')
        print('LATE_KERNEL',n,p.returncode,rec['seconds'],p.stdout[-250:],p.stderr[-200:],flush=True)
        if p.returncode or p.stderr or 'warning:' in p.stdout or 'sorryAx' in p.stdout:raise RuntimeError(p.stdout[-1000:]+p.stderr)
        return rec['seconds']
    check('PhysicalFast','import Common\n'+txt[a:b]+'\n')
    check('PacketBoard',(HERE/'PacketBoard.lean').read_text())
    dump='''import PhysicalFast
import DisjointInitial
def nodes (handle : IO.FS.Handle) (t : W40MaskTrie.Trie) (base stride : Nat) : IO Unit := do
  match t with
  | .empty => pure ()
  | .node word left right =>
    handle.putStrLn s!"{base} {word}"
    nodes handle left (base+stride) (2*stride)
    nodes handle right (base+2*stride) (2*stride)
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected original ranks")
  let raw ← IO.FS.readFile file
  let ranks := (raw.trimAscii.toString.splitOn " ").map String.toNat!
  let mut b := W40DisjointInitial.normalized
  let mut atVisit := 0
  let u : Nat := (1 <<< 17329)-1
  for j in ranks do
    b := W40TrieFastSweep.propagate b u (W40Joint.read j)
    atVisit := atVisit+1
    if [7200,16800,30000].contains atVisit then
      let handle ← IO.FS.Handle.mk s!"snapshot{atVisit}.txt" IO.FS.Mode.write
      nodes handle b.bits 0 1
  unless (W40PackedBoard.conflicts b 1040 &&& u) == u do throw (IO.userError "original tape did not close")
  IO.println "Original tape closed 17329. Saved exact trie shapes and Nat column words for every anchor."
'''
    (stage/'Dump.lean').write_text(dump);(out/'Dump.lean').write_text(dump)
    p=subprocess.run([lean,'--run','Dump.lean','ranks.txt'],cwd=stage,env=env,timeout=75,text=True,capture_output=True)
    if p.returncode or p.stderr:raise ValueError(p.stdout+p.stderr)
    samples=[]
    for iteration,k in enumerate(ANCHORS):
        prefix=f'Snapshot{k}'
        snap=(stage/f'snapshot{k}.txt').read_bytes()
        nodes=dict(tuple(map(int,l.split())) for l in snap.splitlines())
        assert len(nodes)==len(snap.splitlines()) and all(0<=v<=2079 for v in nodes)
        numbers={}
        def tree(base,stride):
            if base not in nodes:return 'W40MaskTrie.Trie.empty'
            w=nodes[base]
            if w not in numbers:numbers[w]=len(numbers)
            return f'(.node n{numbers[w]} '+tree(base+stride,2*stride)+' '+tree(base+2*stride,2*stride)+')'
        component=tree(0,1)
        constants=''.join(f'private def n{i} : Nat := {hex(w)}\n' for w,i in numbers.items())
        ranks=tape[k:k+240]
        whole='import PacketBoard\nnamespace '+prefix+'\n'+constants
        whole+='def original : W40PackedBoard.Board := ⟨17329,'+component+'⟩\n'
        whole+='def ranks : List Nat := ['+','.join(map(str,ranks))+']\n'
        whole+=OPTIONS+'def packed : {t : W40PacketBoard.Trie // W40PacketBoard.pack 5 original = t} := by\n'
        whole+='  refine ⟨?v,?e⟩\n  case e => conv => lhs; reduce\n'
        whole+=OPTIONS+'theorem same : W40PacketBoard.agrees 5 packed.val original = true := by decide +kernel\n'
        whole+='end '+prefix+'\n#print axioms '+prefix+'.same\n'
        init_time=check(prefix,whole,False)
        times={}
        for mode in (['Ordinary','Packed'] if iteration%2==0 else ['Packed','Ordinary']):
            name=mode+str(k);ref='('+prefix+'.ranks.map W40Joint.read)'
            expr=('W40TrieFastSweep.sweepFast '+ref+' W40PacketBoard.activeMask '+prefix+'.original' if mode=='Ordinary'
                  else 'W40PacketBoard.sweep 5 '+ref+' '+prefix+'.packed.val')
            ty='W40PackedBoard.Board' if mode=='Ordinary' else 'W40PacketBoard.Trie'
            segment=f'import {prefix}\nnamespace {name}\n'+OPTIONS+f'def value : {{v : {ty} // {expr} = v}} := by\n'
            segment+='  refine ⟨?v,?e⟩\n  case e => conv => lhs; reduce\nend '+name+'\n#print axioms '+name+'.value\n'
            times[mode]=check(name,segment)
        proof=f'import Ordinary{k}\nimport Packed{k}\n'+OPTIONS+f'theorem same{k} : W40PacketBoard.agrees 5 Packed{k}.value.val Ordinary{k}.value.val = true := by decide +kernel\n#print axioms same{k}\n'
        equality=check('Equality'+str(k),proof)
        samples.append(dict(anchor=k,count=len(ranks),roots=len(nodes),distinct_values=len(numbers),rank_sha256=h(encode(ranks)),
            actual_trie_dump_sha256=h(snap),snapshot_seconds=init_time,actual_kernel_seconds=times,equality_seconds=equality))
    report=dict(lean=hosted.VERSION,source_sha256=h(physical),rank_tape_sha256=h(encode(tape)),worlds=17329,visits=len(tape),
                seed_columns_sha256=seed_digest,samples=samples,original_executable_replay=p.stdout)
    (out/'late-profile.json').write_text(json.dumps(report,indent=2)+'\n')
    print('W40_LATE_PROFILE '+json.dumps(report,separators=(',',':')),flush=True)


if __name__=='__main__':
    main()
