"""Complete each of the prepared curves. Retain exact per-class counts and square roots."""
from pathlib import Path
import json,gzip,sys
from math import isqrt
here=Path(__file__).resolve().parent
ps=here.parent/'pell-specializations'
sys.path.insert(0,str(ps))
from native_driver import run

def main():
    models=json.load(gzip.open(here/'projected.json.gz'))
    eligible=sorted((r for r in models if r['status']=='projected'),key=lambda r:r['estimated_streams'])
    assert sum(r['estimated_streams'] for r in eligible)<=1000000
    out=here/'results';out.mkdir(exist_ok=True)
    for count,r in enumerate(eligible,1):
        target=out/f"{r['index']:03d}.json"
        if target.exists():continue
        receipt=run(r,ps/'stream_cf',100000)
        assert receipt['status']=='complete' and receipt['convergent_streams']==r['estimated_streams']
        a,b,c=receipt['abc']
        for x,ys in zip(receipt['all_x'],receipt['square_roots']):
            assert x>0 and (a*x+1)*(b*x+1)*(c*x+1)==int(ys)**2
        tmp=target.with_suffix('.tmp')
        tmp.write_text(json.dumps(receipt,separators=(',',':'))+'\n');tmp.replace(target)
        if receipt['new']:print('EXTRA',r['index'],receipt['abc'],receipt['all_x'],flush=True)
        if count%25==0:print('completed',count,'of',len(eligible),flush=True)

if __name__=='__main__':main()
