"""Collect all checks for a rigid frame with a five-fresh-spoke marker."""
import json,hashlib,sys
from pathlib import Path
P=Path(__file__).resolve().parent
def blob(raw):return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
def bind(m):
    def packet(f):
        b=f.read_bytes()
        return {'name':f.name,'gitBlob':blob(b),'data':json.loads(b)}
    q=packet(P/f'coordinates-{m}.json');w=packet(P/f'words-{m}.json')
    rows=[packet(f) for f in sorted(P.glob(f'word-projections-{m}-*.json'))]
    assert [r['word'] for f in rows for r in f['data']['rows']]==[r['word'] for r in w['data']['words']]
    blocks=[packet(f) for f in sorted(P.glob(f'physical-{m}-*.json'))]
    if q['data']['genericOpen']:return {'model':m,'status':'unresolved generic word graph'}
    grades=[r for b in blocks for r in b['data']['rows']]
    assert [r['h'] for r in grades]==q['data']['support']
    return {'model':m,'phaseOrder':w['data']['torsion'],'wordTableBlob':w['gitBlob'],'wordCount':len(w['data']['words']),
            'projectionPackets':rows,'coordinates':q,'physicalPackets':blocks,'possibleFirstPolynomials':len(grades),
            'physicalBindings':sum(r['physical'] for r in grades),'exactlyDegenerate':sum(r['inadmissible'] for r in grades),
            'intervalCuts':sum(r['excluded'] for r in grades),'largestIntervalCut':max((r['maximumCut'] for r in grades),default=0),
            'openBindings':sum(len(r['tails']) for r in grades)}
if __name__=='__main__':
    m=int(sys.argv[1]);d=bind(m);out=P/f'frame-{m}.json'
    out.write_text(json.dumps(d,separators=(',',':'))+'\n')
    print(m,d.get('possibleFirstPolynomials'),d.get('physicalBindings'),d.get('openBindings'),out.stat().st_size)
