from pathlib import Path
import json,hashlib
R=Path(__file__).resolve().parents[1];B=R/'root';rel=lambda p:str(p.relative_to(R));sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
f=(B/'replay_checkpoint18.py').read_text().replace('checkpoint18','checkpoint19');(B/'replay_checkpoint19.py').write_text(f)
tasks={};prior=json.loads((B/'checkpoint18-tasks.json').read_text());D=B/'root7-orientation';K=B/'theta-infinity';O=B/'odd-infinity';C=R/'c/ratio6/anchor-pairing';N=R/'general/ratio2/nonmatching'
core=['general/ratio2/'+s for s in ['classes.gp','pair.gp','shared45.gp','outer_fields.gp','matching-descent/global.gp','twist7-certificate/replay.py','twist7-certificate/final.json','twist7-certificate/TWIST7_REDUCTION.md','twist7-certificate/good_flags.gp','twist4-certificate/good_group.gp','jacobian/JACOBIAN_RANK.md','field36-work/TRUE_DIRECTIONS.md']]+['root/replay_ratio2.py','root/OVERLAP72_REVIEW.md']
def t(n,base,target,cmd,extras,ms=()):
 tasks[n]=dict(cwd=rel(base),target=target,command=cmd,manifests=list(ms),extra=sorted(set(str(s)if not isinstance(s,Path)else rel(s)for s in extras)))
z=[D/k for k in ['compute.py','oriented.json','join.py','result.json','dyadic.py','dyadic.gp','dyadic.json','prime37.py','prime37.json','prime829.py','prime829.json','cert72.py','cert72.json','independent72.py','independent72.json']]
for n,cmd,out in [('orientation-fields','compute.py','oriented.json'),('orientation-seven','join.py','result.json'),('dyadic-orientation','dyadic.py','dyadic.json'),('prime37-global-sign','prime37.py','prime37.json'),('prime829-lift16','prime829.py','prime829.json'),('mod72-full-tables','cert72.py','cert72.json'),('mod72-independent-join','independent72.py','independent72.json')]:
 t(n,D,out,['@PYTHON',cmd],core+z)
theta=[p for p in K.iterdir()if p.is_file()]+[K/'THETA_AND_NODE.md']+['search2/ratio2-degree10/'+s for s in ['DEGREE_TEN.md','field.gp','field.txt','resolvent.py','resolvent.json']]+core
for n,cmd,out in [('theta-local-places','places.gp','places.txt'),('theta-permutations','theta.py','theta.json'),('nodal-sylow','nodal.py','nodal-result.json'),('ramified-flags','flags509.py','flags509.json')]:t(n,K,out,['@GP','-fq',cmd]if cmd.endswith('.gp')else['@PYTHON',cmd],theta)
for n,cmd,out in [('infinity-frobenius','frob.gp','frob.txt'),('infinity-counts','verify.py','result.json')]:t(n,O,out,['@GP','-fq',cmd]if cmd.endswith('.gp')else['@PYTHON',cmd],[p for p in O.iterdir()if p.is_file()]+core)
for j,tar in [(1,'first_cover_replay.json'),(2,'sum8404992_cover_replay.json')]:t('nonmatching-cover-'+str(j),N,tar,['@PYTHON','verify_cover.py','--gp','@GP','--point',str(j)],core+[N/'compact.json'],[(rel(N/'FIRST_COVERS_SHA256SUMS'),rel(N))])
nn=N/'first-pairing'; extras=core+[N/'compact.json']+['general/ratio2/matching-pairing/verified/'+s for s in ['setup.gp','fisher.gp','fisher_product.gp','point8404992.gp']]+['general/ratio2/matching-pairing/fisher-local/'+s for s in ['charts_verify.gp','charts.gp','evaluate.gp','places.gp']]
for s in (nn/'replay.py').read_text().splitlines():
 if 'files +=' in s:print(s[:200])
t('nonmatching-pairing',nn,'pairing.json',['@PYTHON','replay.py','--gp','@GP'],extras,[(rel(nn/'PAIRING_SHA256SUMS'),rel(nn))])
cmd='../../next-ratio/fields.gp ../pair.gp ../mask3/anchor_basis.gp ../mask3/mask3sel.gp ../extra-symbols/sources.gp verify.gp'.split()
t('six-E3-pairing',C,'receipt.txt',['@GP','-fq','-s','560M',*cmd],[(C/s).resolve()for s in cmd],[(rel(C/'MANIFEST.sha256'),rel(C))])
# Every exact arithmetic certificate from the previous checkpoint stays available using its own pinned archive.
(B/'checkpoint19-tasks.json').write_text(json.dumps(tasks,indent=2)+'\n')
