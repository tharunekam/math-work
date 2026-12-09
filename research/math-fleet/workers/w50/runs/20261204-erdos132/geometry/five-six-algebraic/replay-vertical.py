"""Check the exact Git-bound vertical phase blocks; pass --recompute for full arithmetic."""
import hashlib,json,runpy,subprocess,sys,tempfile
from pathlib import Path
P=Path(__file__).resolve().parent
folder=P/'first-fibers'
summary=json.loads((folder/'vertical-complete.json').read_text())
def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
for row in summary:
    data={}
    for name,sha in row['sources'].items():
        raw=(folder/name).read_bytes()
        assert blob(raw)==sha
        data[name]=json.loads(raw)
    stem=next(n[:-5] for n in data if '-' not in n)
    f=data[stem+'.json'];r=data[stem+'-result.json'];e=data[stem+'-exact.json']
    assert [str(x) for x in f['h']]==row['firstTrace']
    assert r['pairs']==row['signedBindings'] and r['closed']==row['intervalExclusions']
    assert r['badHost']==row['inadmissibleHosts'] and len(e)==len(r['tails'])==row['exactTailBindings']
    assert len(f['seconds'])==row['secondTracePolynomials']
    parts=[p for rr in e for p in rr['pieces']]
    assert len(parts)==row['terminalFields'] and all(v['unresolved']==0 for v in parts)
    assert [t['maximumIncludingPins'] for v in parts for t in v['fixedPaletteGrades']]==row['fullPaletteMaxima']
    assert all(z<17 for z in row['fullPaletteMaxima'])
    if '--recompute' in sys.argv:
        F=runpy.run_path(str(P/'fixed-first-fibers.py'));E=runpy.run_path(str(P/'exact-physical.py'))
        assert F['fixed'](1,tuple(map(int,f['h'])))==f
        with tempfile.TemporaryDirectory() as t:
            out=Path(t)/'interval.json'
            subprocess.run(['node',str(P/'fixed-physical.js'),str(folder/(stem+'.json')),str(out)],check=True)
            assert json.loads(out.read_text())==r
        assert E['terminal'](f,r)==e
    print(row['order'],row['signedBindings'],row['terminalFields'])
