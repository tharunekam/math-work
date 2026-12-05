"""Select the exact 613 live forced-orbit cases and materialize their certified 439344-cell matrix."""
import argparse,base64,hashlib,json,runpy,subprocess,sys,zlib
from pathlib import Path
def main():
 p=argparse.ArgumentParser(description=__doc__)
 for n in ('pos','frontier','live','physical','prepare','output'):p.add_argument('--'+n,type=Path,required=True)
 a=p.parse_args();r=lambda f:json.loads(f.read_bytes());m=r(a.live)['per_support'];f=r(a.frontier)
 flags=[zlib.decompress(base64.b64decode(z['bitmaps']['final439344']))for z in m]
 f['follow']=[q for q in f['follow']if flags[q['support']][(q['signed_id']-1)//8]>>(q['signed_id']-1)%8&1]
 assert len(f['follow'])==613;a.output.mkdir(parents=True,exist_ok=True)
 (a.output/'period-frontier.json').write_text(json.dumps(f,sort_keys=True,separators=(',',':'))+'\n')
 pp=a.pos/'nonvector-plane-1'/'translated-line-search'/'input.json'
 subprocess.run([sys.executable,str(a.prepare),str(a.output/'period-frontier.json'),str(pp),str(a.output/'period.in')],check=True)
 g=runpy.run_path(str(a.physical));_,mask,_=g['build_files'](a.pos);new=g['blob'](r(a.pos/'short-domain'/'general-pair-forbidden-sums.json'))
 b=bytearray(x|y for x,y in zip(mask,new));pencil=a.pos/'nonvector-plane-1'/'native-pair-census'/'pencil-41'
 ss=r(pencil/'fragment-intersections.json')['new_excluded']+r(pencil/'four-vector-planes.json')['added_excluded_values']+[1775]
 for t in ss:
  for d in g['arms'](41,t):
   k=2187*d+t;b[k//8]|=1<<(k%8)
 assert hashlib.sha256(b).hexdigest()=='4175352d65ff12fbcff83540ee40b2b02b0832cbd8a4273046a71cd53525d7f8';(a.output/'mask.bin').write_bytes(b)
 certified=sorted(set(r(pp)['certified_nonshort'])|{52});(a.output/'old-nonshort.txt').write_text(' '.join(map(str,certified))+'\n')
if __name__=='__main__':main()
