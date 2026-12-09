"""Exact joint decomposition of each angular root with the fixed cyclotomic phase."""
import json,sys,runpy
from pathlib import Path
from flint import fmpz_poly as ZP
P=Path(__file__).resolve().parent
E=runpy.run_path(str(P.parent/'rigid-three-physical/exact.py'))
models=json.loads((P.parent/'center-four-rim/low-angular-models.json').read_text())
def run(m,c):
 z=json.loads((P/f'angular-{m}-{c}.json').read_text());n=models[m]['torsion'];phase=tuple(map(int,ZP.cyclotomic(n)));ret={}
 if n<=2:return ret
 for vals in z['firstCoordinate']:
  h=tuple(map(int,vals))
  if ZP(list(h)).is_cyclotomic():continue
  l,parts=E['primitive'](h,phase);rows=[]
  for f in parts:
   J,x,w=E['physical_field'](h,phase,l,f)
   rows.append({'lambda':l,'p':list(map(str,f)),'t':list(map(str,x.coeffs())),'w':list(map(str,w.coeffs()))})
  ret[','.join(map(str,h))]=rows
 return ret
if __name__=='__main__':
 m=int(sys.argv[1]);c=sys.argv[2];r=run(m,c);(P/f'primitive-{m}-{c}.json').write_text(json.dumps(r,separators=(',',':'))+'\n')
 print(m,c,len(r),sum(map(len,r.values())),flush=True)

