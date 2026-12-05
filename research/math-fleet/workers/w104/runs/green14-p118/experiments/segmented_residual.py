"""Produce independently replayable blocks for the fully geometry-driven eight-lane search."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

base = Path(__file__).resolve().parent.parent
sys.path.insert(0,str(base / 'upstream'))
from packed import N, propagate
from vector_select import candidates


def build_modules(source, output, branch_limit):
    source_text = source.read_text()
    rows = [line for line in source_text.splitlines() if line.startswith('def ')]
    red = int(next(line.split(':=',1)[1] for line in rows if line.startswith('def reds ')), 0)
    blue = int(next(line.split(':=',1)[1] for line in rows if line.startswith('def blues ')), 0)
    width = int(re.search(r'fastCover (\d+) reds',source_text).group(1))
    broadcast = ((1 << (width*N))-1)//((1 << width)-1)
    full = (1 << width)-1
    prefix = 'Segment' + source.stem
    namespace = 'Green14Packed.Sweep.Iteration.'+prefix
    schedule = []
    def write(name, imports, declarations):
        parts = ['import '+m for m in imports]+['namespace '+namespace, 'set_option maxHeartbeats 0',
                 'set_option maxRecDepth 100000', *declarations, 'end '+namespace]
        data = ('\n'.join(parts)+'\n').encode()
        (output/(name+'.lean')).write_bytes(data)
        schedule.append({'module':name,'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest()})
    case = prefix+'Data'
    write(case,['SegmentedGeometry'],[*rows,f'def w := {width}',
          f'def broadcast (live : Nat) : Nat := {hex(broadcast)} * live',
          'def input0 : State := packedStart w reds blues'])
    def solve(r,b,alive):
        live,rr,bb,sweeps=propagate(width,r,b,alive=alive)
        if not live:
            return {'splits':0,'fuel':sweeps,'height':0}
        marks=candidates(width,rr,bb)
        if not marks:raise ValueError('no available splitting point')
        ys=solve(rr|marks,bb,live);ns=solve(rr,bb|marks,live)
        return {'alive':live,'r':rr,'b':bb,'mark':marks,'yes':ys,'no':ns,'sweeps':sweeps,
                'splits':1+ys['splits']+ns['splits'],'height':1+max(ys['height'],ns['height']),
                'fuel':max(sweeps,ys['fuel'],ns['fuel'])}
    root=solve(red,blue,full)
    def emit(tree,index,origin):
        name=prefix+'Case'+str(index)
        inp='input'+str(index)
        if tree['splits']<=branch_limit:
            proof=f'theorem closed{index} : RefutedState w {inp} := endGeometry w broadcast {tree["fuel"]} {tree["height"]} {inp} (by decide +kernel)'
            write(name,[origin],[proof])
            return name
        form=prefix+'Step'+str(index)
        nexts='normalized'+str(index)
        mark='selected'+str(index)
        t=2*index+1;f=t+1
        declarations=[
          f'def {nexts} : State := ⟨{hex(tree["r"])}, {hex(tree["b"])}, {hex(tree["alive"])}⟩',
          f'def {mark} : Nat := {hex(tree["mark"])}',
          f'def input{t} := markLanes {nexts} {mark} true',
          f'def input{f} := markLanes {nexts} {mark} false',
          f'theorem transition{index} : advance w broadcast {tree["sweeps"]} {inp} (fun u => sameState u {nexts}) = true := by decide +kernel',
          f'theorem selection{index} : highestMark w (vectorRows w {nexts}) = {mark} := by decide +kernel']
        write(form,[origin],declarations)
        left=emit(tree['yes'],t,form);right=emit(tree['no'],f,form)
        proof=f'theorem closed{index} : RefutedState w {inp} := joinGeometry w broadcast {tree["sweeps"]} {inp} {nexts} {mark} transition{index} selection{index} closed{t} closed{f}'
        write(name,[left,right],[proof])
        return name
    top=emit(root,0,case)
    write(prefix+'Join',[top],[
          'theorem geometry_coverage : fastCover w reds blues tree (pinWidth w pins ⟨0,0,lowMask (1*w)⟩) = true := by decide +kernel',
          'theorem case_closed : SolvedPins pins := solveGeometry w pins tree reds blues geometry_coverage closed0',
          '#print axioms case_closed'])
    return {'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'geometry_splits':root['splits'],
            'kernel_subtree_limit':branch_limit,'independent_modules':schedule}


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('source',type=Path);ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--lean',type=Path,required=True);ap.add_argument('--split-limit',type=int,default=2)
    cfg=ap.parse_args();cfg.out.mkdir(parents=True,exist_ok=True)
    receipt=cfg.out/'segmented-geometry.json'
    prior=json.loads(receipt.read_bytes()) if receipt.is_file() else {"independent_modules":[]}
    previously={row["module"]:row for row in prior["independent_modules"] if row.get("exit")==0}
    report=build_modules(cfg.source,cfg.out,cfg.split_limit)
    lean=cfg.lean.resolve()
    report['version']=subprocess.check_output([str(lean),'--version'],text=True).strip()
    if '819816b2' not in report['version']:raise ValueError('pinned toolchain required')
    for row in report['independent_modules']:
        name=row['module'];start=time.monotonic()
        imports=[l.split()[1] for l in (cfg.out/(name+'.lean')).read_text().splitlines() if l.startswith('import ')]
        dependencies={}
        for dep in imports:
            local=cfg.out/(dep+'.olean')
            source=local if local.is_file() else cfg.source.parent/(dep+'.olean')
            dependencies[dep]=hashlib.sha256(source.read_bytes()).hexdigest()
        row['imports_sha256']=dependencies
        artifact=cfg.out/(name+'.olean')
        earlier=previously.get(name,{})
        if (prior.get('version')==report['version'] and earlier.get('sha256')==row['sha256'] and
                earlier.get('imports_sha256')==dependencies and artifact.is_file() and
                earlier.get('olean_sha256')==hashlib.sha256(artifact.read_bytes()).hexdigest()):
            row.update(earlier)
            continue
        pr=subprocess.run([str(lean),'-j1','-M','1100','-o',name+'.olean',name+'.lean'],cwd=cfg.out,
                          env={**os.environ,'LEAN_PATH':os.pathsep.join([str(cfg.out.resolve()),str(cfg.source.parent.resolve())])},
                          capture_output=True)
        row.update({'exit':pr.returncode,'wall_seconds':round(time.monotonic()-start,3),
                    'output':(pr.stdout+pr.stderr).decode()})
        if pr.returncode==0:
            row['olean_sha256']=hashlib.sha256(artifact.read_bytes()).hexdigest()
        print(name,pr.returncode,row['wall_seconds'],flush=True)
        staged=receipt.with_suffix('.tmp')
        staged.write_text(json.dumps(report,indent=2)+'\n')
        staged.replace(receipt)
        if pr.returncode or 'sorryAx' in row['output']:raise ValueError(row)


if __name__=='__main__':
    main()
