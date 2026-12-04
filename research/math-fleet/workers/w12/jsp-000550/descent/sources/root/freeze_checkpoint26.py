from pathlib import Path
import json
R=Path(__file__).resolve().parents[1];B=R/'root';G='general/length6-arch';S='search2/length6-arch';I='search2/length6-independent';P='c/length6-real-periods';F='root/six-final';T={}
def put(n,d,o,c,m=[],ex=[]):T[n]=dict(cwd=d,target=o,command=c,manifests=[[d+'/'+v,d] for v in m],extra=ex)
put('four-elliptic-groups-and-heights',G,'replay.txt',['@PYTHON','replay.py'],['MANIFEST.sha256'])
put('eight-lattices',S,'verified.json',['@PYTHON','replay.py'],['LENGTH6_SHA256SUMS'])
put('four-curve-differential',P,'algebra.json',['@PYTHON','algebra.py'],['MANIFEST.sha256'])
put('elliptic-enclosures',P,'verification.json',['@PYTHON','verify.py'],['MANIFEST.sha256'])
for r in ['2','5','10','5over2']:
 for d in [512,4500]:
  put('elliptic-'+r+'-'+str(d),P,f'r{r}/periods{d}.json',['@PYTHON','periods.py',r,'--basis','basis.json','--digits',str(d)]+(['--quadrature'] if d==512 else []),['MANIFEST.sha256'])
for name,f,o in [('independent-directions','enumerate.py','solutions.json'),('elliptic-map-review','direct_map.py','direct_map.json'),('induction-review','induction.py','induction.json')]:
 put(name,I,o,['@PYTHON',f],[],[str(v.relative_to(R)) for v in (R/I).iterdir() if v.is_file()])
put('all-pairs',F,'complete.json',['@PYTHON','classify_six.py'],[],[F+'/classify_six.py',F+'/complete.json'])
(B/'checkpoint26-tasks.json').write_text(json.dumps(T,indent=2)+'\n')
