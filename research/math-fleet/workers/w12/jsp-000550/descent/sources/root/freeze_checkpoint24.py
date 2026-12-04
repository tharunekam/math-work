from pathlib import Path
import json
R=Path(__file__).resolve().parents[1];B=R/'root';D='general/ratio32-arch';P='c/ratio32-real-periods';S='search2/ratio32-arch';F='root/three-halves-final';E='root/arch-height';T={}
def put(n,d,o,c,m=[],ex=[]):T[n]=dict(cwd=d,target=o,command=c,manifests=[[d+'/'+v,d] for v in m],extra=ex)
put('rank-heights-and-pole',D,'replay.txt',['@PYTHON','replay.py','--gp','@GP'],['MANIFEST.sha256'])
put('two-real-lattices',S,'replay.json',['@PYTHON','replay.py'],['ARCH_SHA256SUMS'])
put('numeric-gaudron',S,'cutoff.json',['@PYTHON','cutoff.py'],['ARCH_SHA256SUMS'])
for i in (64,512):
 put(f'real-periods-{i}',P,f'periods{i}.json',['@PYTHON','integrate.py','--digits',str(i)],['MANIFEST.sha256'])
put('analytic-bounds',P,'bounds.json',['@PYTHON','bounds.py'],['MANIFEST.sha256'])
put('high-nesting',P,'high-verification.json',['@PYTHON','verify_high.py'],['MANIFEST.sha256'])
put('gmp-integrals-18000',F,'precise.json',['@PYTHON','replay_precise.py'],[],[F+'/replay_precise.py',F+'/precise.json',P+'/fast_integrate.py',P+'/integrate.py',P+'/periods18000.json','c/ratio2-real-periods/taylor.cpp','c/ratio2-real-periods/fast_integrate.py'])
put('all-integral-scales',E,'farey-three-halves-11.json',['@PYTHON','farey.py','2','3','11'],[],[E+'/farey.py',E+'/farey-three-halves-11.json'])
(B/'checkpoint24-tasks.json').write_text(json.dumps(T,indent=2)+'\n')
