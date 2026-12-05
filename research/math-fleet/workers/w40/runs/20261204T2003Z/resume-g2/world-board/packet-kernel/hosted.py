"""Measure packed physical board columns in Lean's ordinary kernel on identical actual row lists."""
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
from slice import hosted,h

OPTIONS='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 100000000 in\n'


def main():
    stage,out,rows,seed,original,seed_digest,_=materialize()
    lean=str(Path(sys.argv[3]).resolve())
    env=dict(os.environ,LEAN_PATH=str(stage))
    packed=(WORLD/'alternate-witness'/'hosted-47475520662-keep-bits.xz').read_bytes()
    assert h(packed)=='03696d90c4e45d8b1c8562c51f487c67d9d749ab003557478a459ccfd0f7ed8e'
    keep=int.from_bytes(lzma.decompress(packed),'little')
    tape=[j for i,j in enumerate(original) if keep&(1<<i)]
    assert len(tape)==35161 and h(encode(tape))=='915f89002b82437435cccf451de81d9bfe757b16896cc72b395b7102903d0645'
    source=lzma.decompress(next((WORLD/'specialized-certificate').glob('*.lean.xz')).read_bytes())
    assert h(source)=='c242bbbc4254b85e591c7d1d316b39109284c13874bd11f4ffd99f70abe29cfb'
    text=source.decode()
    x=text.index('namespace W40TrieUpdate\n')
    y=text.index('end W40TrieFastSweep',x)+len('end W40TrieFastSweep')
    records={}
    def build(name,src,required=True):
        path=stage/(name+'.lean');path.write_text(src);(out/path.name).write_text(src)
        cmd=[lean,'-j1','-DElab.async=false','-s','131072','-o',name+'.olean',name+'.lean']
        t=time.monotonic()
        try:
            r=subprocess.run(cmd,cwd=stage,env=env,timeout=85,capture_output=True,text=True)
            stdout=r.stdout;stderr=r.stderr;rc=r.returncode
        except subprocess.TimeoutExpired:
            stdout='';stderr='85 second bound';rc=124
        item=dict(exit=rc,seconds=round(time.monotonic()-t,3),source_sha256=h(src.encode()),
                  command=cmd,stdout=stdout,stderr=stderr)
        if rc==0:
            obj=stage/(name+'.olean')
            item.update(olean_bytes=obj.stat().st_size,olean_sha256=h(obj.read_bytes()))
        records[name]=item
        (out/'builds.json').write_text(json.dumps(records,indent=2)+'\n')
        print('KERNEL',name,rc,item['seconds'],stdout[-280:],stderr[-160:],flush=True)
        valid=rc==0 and not stderr and 'warning:' not in stdout and 'sorryAx' not in stdout
        if required and not valid:raise RuntimeError(name+': '+stdout[-1600:]+stderr[-600:])
        return valid
    build('PhysicalFast','import Common\n'+text[x:y]+'\n#print axioms W40TrieFastSweep.sweepFast_eq\n')
    build('PacketBoard',(HERE/'PacketBoard.lean').read_text())
    batches=[tape[i:i+240] for i in range(0,720,240)]
    ranks='import PhysicalFast\nnamespace PhysicalRanks\nopen W40PackedBoard\n'
    for i,ids in enumerate(batches):
        ranks+='def ranks'+str(i)+' : List Nat := ['+','.join(map(str,ids))+']\n'
        ranks+=OPTIONS+f'def rows{i} : {{ cs : List (List Lit) // ranks{i}.map W40Joint.read = cs }} := by\n'
        ranks+='  refine ⟨?v,?e⟩\n  case e => conv => lhs; reduce\n'
    build('PhysicalRanks',ranks+'end PhysicalRanks\n#print axioms PhysicalRanks.rows2\n')
    modes=['Reference','P0','P3','P5','P7']
    healthy=set(modes)
    def create(name,imports,used,ty,expr):
        src=''.join('import '+s+'\n' for s in imports)+'namespace '+name+'\n'
        src+=OPTIONS+'def obj : { x : '+ty+' // '+expr+' = x } := by\n'
        src+='  refine ⟨?v,?e⟩\n  case e => conv => lhs; reduce\n'
        return src+'end '+name+'\n#print axioms '+name+'.obj\n'
    def pilotmode(mode,step,dynamic=False):
        first=(step==0)
        suffix='Uncached' if dynamic else ''
        name=mode+suffix+'Step'+str(step+1)
        imports=['PhysicalRanks','PacketBoard','DisjointInitial']
        if not first:imports.append(mode+'Step'+str(step))
        rv='(PhysicalRanks.ranks'+str(step)+'.map W40Joint.read)' if dynamic else 'PhysicalRanks.rows'+str(step)+'.val'
        if mode=='Reference':
            ty='W40PackedBoard.Board'
            old='W40DisjointInitial.normalized' if first else mode+'Step'+str(step)+'.obj.val'
            expr=f'W40TrieFastSweep.sweepFast {rv} W40PacketBoard.activeMask {old}'
        else:
            power=int(mode[1:])
            ty='W40MaskTrie.Trie'
            if first:
                imports.append(mode+'Initial')
                old=mode+'Initial.obj.val'
            else:old=mode+'Step'+str(step)+'.obj.val'
            expr=f'W40PacketBoard.sweep {power} {rv} {old}'
        return name,create(name,imports,mode,ty,expr)
    for mode in modes[1:]:
        power=int(mode[1:]);name=mode+'Initial'
        expr='W40DisjointInitial.normalized.bits' if power==0 else f'W40PacketBoard.pack {power} W40DisjointInitial.normalized'
        if not build(name,create(name,['DisjointInitial','PacketBoard'],mode,'W40MaskTrie.Trie',expr),False):
            healthy.remove(mode)
            continue
        src=f'import {name}\n'+OPTIONS+f'theorem {name}Agrees : W40PacketBoard.agrees {power} {name}.obj.val W40DisjointInitial.normalized = true := by decide +kernel\n#print axioms {name}Agrees\n'
        if not build(name+'Agreement',src,False):healthy.remove(mode)
    comparisons=[]
    for step in range(len(batches)):
        order=modes if step%2==0 else list(reversed(modes))
        for mode in order:
            if mode not in healthy:continue
            name,src=pilotmode(mode,step)
            if not build(name,src,mode=='Reference'):healthy.remove(mode)
        for mode in modes[1:]:
            if mode not in healthy:continue
            power=int(mode[1:]);name=mode+'Step'+str(step+1);ref='ReferenceStep'+str(step+1)
            eq=f'import {ref}\nimport {name}\n'+OPTIONS+f'theorem {name}Agrees : W40PacketBoard.agrees {power} {name}.obj.val {ref}.obj.val = true := by decide +kernel\n#print axioms {name}Agrees\n'
            if not build(name+'Agreement',eq,False):healthy.remove(mode)
        comparisons.append(dict(step=step+1,ranks=len(batches[step]),state_times={m:records[m+'Step'+str(step+1)]['seconds'] for m in modes if m+'Step'+str(step+1) in records}))
    totals={m:round(sum(records[m+'Step'+str(i+1)]['seconds'] for i in range(len(batches))),3) for m in healthy}
    options=[m for m in modes[1:] if m in healthy]
    if options:
        best=min(options,key=totals.get)
        for m in ['Reference',best]:
            nm,src=pilotmode(m,0,True);build(nm,src)
    report=dict(lean=hosted.VERSION,physical_source_sha256=h(source),seed_columns_sha256=seed_digest,
        closing_rank_tape_sha256=h(encode(tape)),ranks_in_tape=len(tape),ranks_compared=sum(map(len,batches)),
        rank_batches_sha256=[h(encode(b)) for b in batches],column_bits=17329,columns=2080,
        comparisons=comparisons,totals=totals,fully_verified=sorted(healthy),
        initial_conversion={m:records[m+'Initial']['seconds'] for m in modes[1:]},
        dynamic_first_step={m:records[m+'UncachedStep1']['seconds'] for m in modes if m+'UncachedStep1' in records})
    (out/'packet-report.json').write_text(json.dumps(report,indent=2)+'\n')
    print('W40_PACKET_RESULT '+json.dumps(report,separators=(',',':')),flush=True)


if __name__=='__main__':
    main()
