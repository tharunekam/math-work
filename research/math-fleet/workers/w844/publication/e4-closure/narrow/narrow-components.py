"""Rebuild registered numeric proof terms without the unrelated conjecture ancestors."""
import hashlib,json,os,subprocess,datetime,resource
from pathlib import Path
w=Path.cwd(); base=w.parents[1]/'native-lean'; lean=base/'toolchains/lean-4.33.1-linux/bin/lean'
scope='OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1'
win=scope+'_H3_R1'
registered=Path('OMAReductions')/(win[4:]+'.lean')
src=registered.read_text();body=src[src.index('-- Credit:'):] if '-- Credit:' in src else src[src.index('open Finset'):]
body=body.replace(win,'W844OriginalFifthWindows').replace(scope,'W844OriginalFifthHypotheses')
header='module\npublic import W844OriginalFifthHypotheses\n\n@[expose] public section\n\n'
logic=header+body+"""
namespace W844OriginalFifthSeven
theorem exact_count
    (quotient : W844OriginalFifthHypotheses.H1)
    (large : W844OriginalFifthHypotheses.H2)
    (modular : W844OriginalFifthHypotheses.H4)
    (first : W844OriginalFifthWindows.H1)
    (second : W844OriginalFifthWindows.H2)
    (third : W844OriginalFifthWindows.H3)
    (fourth : W844OriginalFifthWindows.H4) :
    Nat.primeCounting 30110134441897 = 1003670521508 :=
  W844OriginalFifthHypotheses.exact_count quotient large
    (W844OriginalFifthWindows.main first second third fourth) modular
end W844OriginalFifthSeven
#print axioms W844OriginalFifthWindows.main
#print axioms W844OriginalFifthSeven.exact_count
"""
Path('W844OriginalFifthSeven.lean').write_text(logic)
bindings=[]
for p in sorted(w.glob('W844Input*.lean')):
 lines=p.read_text().splitlines(keepends=True);body=''.join(lines[next(i for i,line in enumerate(lines) if line.startswith('namespace ')):])
 rep=body.replace(win,'W844OriginalFifthWindows').replace(scope,'W844OriginalFifthHypotheses')
 assert body.count('OMA.')==1 and 'OMA.' not in rep
 # The mathematical body changes only the qualifier of its final result type.
 out='W844Local'+p.stem[4:]
 imports=['W844OriginalFifthSeven','Mathlib.Data.Nat.BitIndices','Mathlib.Data.Nat.Bitwise','Mathlib.Tactic.Linarith','Mathlib.Tactic.Ring','Mathlib.Tactic.Positivity','Mathlib.Tactic.NormNum','Mathlib.Tactic.IntervalCases','Mathlib.Tactic.GCongr']
 dst='module\n'+''.join('public import '+m+'\n' for m in imports)+'\n@[expose] public section\n\n'+rep+'\n#print axioms '+p.stem+'.result\n';Path(out+'.lean').write_text(dst)
 hashstr=lambda s:hashlib.sha256(s.encode()).hexdigest()
 bindings.append(dict(source=p.name,source_sha256=hashstr(p.read_text()),new=out+'.lean',new_sha256=hashstr(dst),original_body=hashstr(body),changed_qualifier_only=True))
Path('narrow-bindings.json').write_text(json.dumps(bindings,indent=2)+'\n')
env=dict(os.environ,LEAN_PATH=str(w)+':'+(base/'package-paths.txt').read_text().strip())
results=[];now=lambda:datetime.datetime.now(datetime.timezone.utc)
for m in ['W844OriginalFifthSeven','W844LocalInputPart2']:
 cmd=[str(lean),'-j','1','-M','1600','-o',m+'.olean',m+'.lean'];start=now()
 with open(m+'.stdout','w') as o,open(m+'.stderr','w') as e:run=subprocess.run(cmd,env=env,stdout=o,stderr=e)
 end=now();record=dict(module=m,command=cmd,exit=run.returncode,started=start.isoformat(),finished=end.isoformat(),elapsed_seconds=(end-start).total_seconds(),peak_child_rss_so_far_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,source_sha256=hashlib.sha256(Path(m+'.lean').read_bytes()).hexdigest(),stdout=Path(m+'.stdout').read_text(),stderr=Path(m+'.stderr').read_text())
 if run.returncode==0:record['olean_sha256']=hashlib.sha256(Path(m+'.olean').read_bytes()).hexdigest()
 results.append(record);Path('narrow-seven-receipt.json').write_text(json.dumps(results,indent=2)+'\n')
 print(m,run.returncode,round(record['elapsed_seconds'],2),'seconds',record['stdout'][-1500:],record['stderr'][-300:],flush=True)
 if run.returncode:break
