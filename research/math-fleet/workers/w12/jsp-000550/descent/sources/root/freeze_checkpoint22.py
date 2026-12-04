from pathlib import Path
import json
R=Path(__file__).resolve().parents[1];B=R/'root';T=B/'checkpoint22-tasks.json';tasks={}
A='root/affine-depth2';D='c/ratio6/rational-pullback';S='search2/ratio2-center216'
def task(name,where,out,cmd,man=[],extra=[]):
 tasks[name]=dict(cwd=where,target=out,command=cmd,manifests=man,extra=extra)
ax=[A+'/'+x for x in ('AFFINE_ENDPOINT.md','THETA_TRANSLATES.md','weights.py','weights.json','charts.py','charts.json','units.gp','units.txt','unitlog.py','unitlog.json','control_basis.py','control_basis.json')]+['general/ratio2/twist4-certificate/JACOBIAN_RANK.md','general/ENDOMORPHISM_CERTIFICATES.md','root/three-lift/CONGRUENCE216.md','root/odd-infinity/ODD_INFINITY.md','root/magma-brave/jacobian-height.txt','root/magma-brave/jacobian-full-basis.txt','root/magma-brave/jacobian-full-basis-editor.txt']
for name,s in [('affine-weights','weights'),('theta-charts','charts'),('dyadic-independent-unit-logs-37','unitlog'),('full-control-basis','control_basis')]:
 task(name if name!='dyadic-independent-unit-logs-37'else 'independent-unit-logs-37',A,s+'.json',['@PYTHON',s+'.py'],[],ax)
task('pole-field-units',A,'units.txt',['@GP','-fq','units.gp'],[],ax)
for n,s,out in [('root3-group-cohomology','cohomology.py','cohomology.json'),('root3-local-points','local_genus17.gp','local_genus17.txt')]:
 task(n,D,out,['@PYTHON',s]if s.endswith('.py')else['@GP','-fq','-s','320M','../../next-ratio/fields.gp',s],[[D+'/PULLBACK_SHA256SUMS',D]])
for n,sc,out in [('center216-quotient-review','verify.py','checked.json'),('archimedean-height-geometry','height_geometry.py','height_geometry.json')]:
 task(n,S,out,['@PYTHON',sc],[[S+'/CENTER216_SHA256SUMS',S]])
T.write_text(json.dumps(tasks,indent=2)+'\n')
