from pathlib import Path
import json
R=Path(__file__).resolve().parents[1];B=R/'root';H=B/'three-lift';rip=lambda p:str(p.relative_to(R))
T=B/'checkpoint21-tasks.json';tasks=json.loads(T.read_text())if T.exists()else{}
C=['general/ratio2/'+s for s in ['classes.gp','pair.gp','shared45.gp','outer_fields.gp','matching-descent/global.gp','twist7-certificate/replay.py','twist7-certificate/final.json','twist7-certificate/TWIST7_REDUCTION.md','twist7-certificate/good_flags.gp','twist4-certificate/good_group.gp','twist4-certificate/even.gp','twist7-certificate/bad3log.gp','twist4-certificate/TWIST4_EXCLUSION.md']]+['root/replay_ratio2.py','root/OVERLAP72_REVIEW.md']+['root/root7-orientation/'+s for s in ['compute.py','independent72.py','cert72.json','prime829.json']]
rs=['targets.py','targets.json','ternlog.py','ternlog.json','cert216.py','cert216.json','verify216.py','verified.json','centers.py','centers.json','make_lean.py','CONGRUENCE216.md']
for n,cmd,out in [('old-ternary-disks','targets.py','targets.json'),('deeper-ternary-logs','ternlog.py','ternlog.json'),('mod216-full-sieve','cert216.py','cert216.json'),('mod216-independent','verify216.py','verified.json'),('integral-center-divisor','centers.py','centers.json'),('lean-center-binding','make_lean.py','../lean/Center216.lean')]:
 tasks[n]=dict(cwd=rip(H),target=out,command=['@PYTHON',cmd],manifests=[],extra=C+[rip(H/k)for k in rs]+['root/lean/Center216.lean'])
D='search2/ratio2-strip-barrier';tasks['positive-test-barrier']=dict(cwd=D,target='barrier.json',command=['@PYTHON','barrier.py'],manifests=[[D+'/BARRIER_SHA256SUMS',D]])
T.write_text(json.dumps(tasks,indent=2)+'\n')
tasks['lean-cut24-binding']=dict(cwd='root/lean',target='OverlapClass.lean',command=['@PYTHON','make_overlap_class.py'],manifests=[],extra=['root/lean/OverlapClass.lean','root/lean/make_overlap_class.py','root/root7-orientation/prime37.json','root/root7-orientation/prime829.json'])
D='general/ratio2/nonmatching/second-pairing'
for mask in [2277420,11248096,12894384]:
 tasks['CT-nonzero-'+str(mask)]=dict(cwd=D,target=f'result_{mask}.json',command=['@PYTHON','replay.py','--gp','@GP','--mask',str(mask)],manifests=[[D+'/NONZERO_SHA256SUMS',D]])
D='c/ratio6/new-partner/four-cover'
tasks['everywhere-4-cover']=dict(cwd=D,target='receipt.txt',command=['@GP','-fq','-s','440M','../../../next-ratio/fields.gp','../../pair.gp','verify.gp'],manifests=[[D+'/MANIFEST.sha256',D]])
D='search2/ratio2-joint-norm'
tasks['joint-two-twists']=dict(cwd=D,target='replayed.expected',command=['@PYTHON','replay.py','--gp','@GP'],manifests=[[D+'/JOINT_SHA256SUMS',D]],extra=[D+'/replayed.expected'])
(R/D/'replayed.expected').write_text('OK eight global square identities, local sums and norm obstruction\n')
T.write_text(json.dumps(tasks,indent=2)+'\n')
D='root/nonzero-crosscheck';RZ='general/ratio2/nonmatching/second-pairing'
tasks['three-signed-products']=dict(cwd=D,target='signs.json',command=['@PYTHON','signs.py'],manifests=[],extra=[D+'/signs.py',D+'/signs.json']+[RZ+'/result_'+str(m)+'.json'for m in (2277420,11248096,12894384)])
T.write_text(json.dumps(tasks,indent=2)+'\n')
