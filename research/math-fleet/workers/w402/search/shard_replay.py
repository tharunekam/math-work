"""Split a generated bound proof across independently compiled kernel jobs."""
import argparse
import concurrent.futures
import datetime
import hashlib
import json
from pathlib import Path
import subprocess
import threading

from render_blocks import JOIN, lookup, lean_list, lean_action
from audit_rows import audit


def generate(rows, bound, directory, width=48):
    audit(rows, bound)
    ns=f'W402.Shard{bound}'
    stages=[[],[],[],[]]
    def write(stage,name,imports,body):
        text='\n'.join('import '+s for s in imports)+f'\n\nnamespace {ns}\n\n'+body+f'\n\nend {ns}\n'
        (directory/(name+'.lean')).write_text(text)
        stages[stage].append(name)

    groups=[]
    for lo in range(0,len(rows),width):
        hi=min(lo+width,len(rows));number=len(groups)
        groups.append((lo,hi))
        lines=[]
        for idx in range(lo,hi):
            n,edges,pivot,seen,actions=rows[idx]
            edges=lean_list(f'({a},{b})' for a,b in edges)
            actions=lean_list(lean_action(a) for a in actions)
            lines.extend([f'def row{idx} : SearchRow :=',
                          f'  ⟨{n},{edges},{pivot},{lean_list(seen)},{actions}⟩',''])
        lines += [f'def lookupGroup{number} (i : ℕ) : SearchRow :=', '  '+lookup(lo,hi)]
        write(0,f'W402Data{number:03d}',['RowCertificate'],'\n'.join(lines))
    dbname='W402ShardDB'
    def select_group(first,last):
        if last-first==1:
            return f'lookupGroup{first} i'
        mid=(first+last)//2
        return f'(if i < {groups[mid][0]} then {select_group(first,mid)} else {select_group(mid,last)})'
    db='def db (i : ℕ) : SearchRow :=\n  '+select_group(0,len(groups))+'\n\n'+JOIN.replace('private theorem','theorem')
    write(1,dbname,stages[0],db)
    for number,(lo,hi) in enumerate(groups):
        lines=[];sequence=0
        def prove(l,r,is_root=False):
            nonlocal sequence
            name=f'group{number}' if is_root else f'local{number}Aux{sequence}'
            sequence+=1
            if r-l<=4:
                lines.extend(['set_option maxRecDepth 100000 in','set_option maxHeartbeats 0 in'])
                expr='by decide +kernel'
            else:
                m=(l+r)//2
                a,b=prove(l,m),prove(m,r)
                expr=f'join (P := fun i => rowValid db {bound} i = true) (offset := {l}) (left := {m-l}) (right := {r-m}) {a} {b}'
            lines.extend([f'theorem {name} : ∀ j : Fin {r-l}, rowValid db {bound} ({l}+j.val) = true :=','  '+expr,''])
            return name
        prove(lo,hi,True)
        write(2,f'W402Proof{number:03d}',[dbname],'\n'.join(lines))
    lines=['open SimpleGraph',''];sequence=0
    def combine(first,last):
        nonlocal sequence
        if last-first==1:return f'group{first}'
        name=f'collect{sequence}';sequence+=1
        m=(first+last)//2
        a,b=combine(first,m),combine(m,last)
        lo=groups[first][0];mid=groups[m][0];hi=groups[last-1][1]
        lines.extend([f'theorem {name} : ∀ j : Fin {hi-lo}, rowValid db {bound} ({lo}+j.val) = true :=',
                      f'  join (P := fun i => rowValid db {bound} i = true) (offset := {lo}) (left := {mid-lo}) (right := {hi-mid}) {a} {b}',''])
        return name
    full=combine(0,len(groups))
    lines.extend([f'theorem verified (i : Fin {len(rows)}) : rowValid db {bound} i = true := by',
                  f'  simpa using {full} i','',
                  'theorem complete {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]',
                  '    (M : Finset V) (many : 3 ≤ Fintype.card V)',
                  f'    (cap : Fintype.card V ≤ {bound}) (few : M.card ≤ 2) (floor : ∀ x, 2 ≤ G.degree x)',
                  '    (ordinary : ∀ x ∉ M, 3 ≤ G.degree x) : Dyadic G :=',
                  f'  conclude G M many cap few floor ordinary db {len(rows)} {len(rows)-1} (by decide) rfl rfl verified'])
    write(3,'W402ShardFinal',stages[2],'\n'.join(lines))
    return stages


def compile_all(stages,directory,receipt,lanes):
    receipt.mkdir(parents=True,exist_ok=True)
    lib=directory/'.lake/build/lib/lean'
    sync=threading.Lock()
    def compile_one(module):
        src=directory/(module+'.lean')
        cmd=['lake','env','lean','-j1','-o',str((lib/(module+'.olean')).relative_to(directory)),src.name]
        started=datetime.datetime.now(datetime.timezone.utc).isoformat()
        process=subprocess.run(cmd,cwd=directory,capture_output=True)
        combined=process.stdout+process.stderr
        (receipt/(module+'.log')).write_bytes(combined)
        item={'module':module,'start':started,'exit':process.returncode,'command':cmd,
              'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'stdout_sha256':hashlib.sha256(combined).hexdigest()}
        with sync:
            with (receipt/'commands.ndjson').open('a') as writer:writer.write(json.dumps(item)+'\n')
            print(module,'exit',process.returncode,combined[-1800:].decode(errors='replace'),flush=True)
        return process.returncode==0
    with concurrent.futures.ThreadPoolExecutor(max_workers=lanes) as pool:
        for stage in stages:
            if not all(list(pool.map(compile_one,stage))):return False
    return True


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bound',type=int);parser.add_argument('rows',type=Path)
    parser.add_argument('mathlib',type=Path);parser.add_argument('receipt',type=Path)
    parser.add_argument('--lanes',type=int,default=3)
    args=parser.parse_args()
    stages=generate(json.loads(args.rows.read_bytes()),args.bound,args.mathlib)
    raise SystemExit(0 if compile_all(stages,args.mathlib,args.receipt,args.lanes) else 1)
