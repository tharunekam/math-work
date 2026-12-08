"""Bind each common trace-pair root/sign and every exact-field tail."""
import hashlib,json,sys
from pathlib import Path
def load(p):return json.loads(p.read_text())
def blob(p):
    b=p.read_bytes();return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\x00'+b).hexdigest()
def summary(root):
    table=root/'table.json';roots=root/'roots.json';D=load(table);R=load(roots);files=sorted(root.glob('rows-*.json'));rows=[r for f in files for r in load(f)];assert [r['k'] for r in rows]==list(range(len(D['strong'])))
    counts={k:0 for k in ['phasePairs','torsion','collisions','wordCut','paletteCut']};tails=[];maxExtras=0
    for v,r in zip(D['strong'],rows):
        a,b=v['pair'];assert len(v['ids'])>=8
        n=2*len(R[str(a)]['rootBoxes'])*len(R[str(b)]['rootBoxes']);assert r['phasePairs']==n==sum(r[k] for k in ('torsion','collisions','wordCut','paletteCut'))+len(r['residual'])
        for k in counts:counts[k]+=r[k]
        maxExtras=max(maxExtras,r['maxExtras']);tails.extend([(r['k'],z[:3]) for z in r['residual']])
    assert maxExtras<12
    modes=set()
    for w in D['words']:assert len(w)==4 and len(set(w))==4;modes.add(sum(v<4 for v in w))
    data={'fullWords':len(D['words']),'fixedSpokeCounts':sorted(modes),'candidateTracePairs':D['allPairs'],'eightWordTracePairs':len(D['strong']),'maxTraceCompatibleWords':D['maxWords'],'boundPhaseCounts':counts,'initialTails':len(tails),'maxExtrasOnPopulationCuts':maxExtras}
    exact=root/'exact.json';left=[]
    if tails:
        e=load(exact);assert [(r['pairIndex'],r['roots']) for r in e]==tails
        for r in e:
            assert r['pieces']
            for piece in r['pieces']:
                if piece['atoms'] or len(piece['unrestrictedIds'])>=8:left.append([r['pairIndex'],r['roots'],piece['factor']])
    data['survivingPieces']=left
    sources=[table,roots,*files]+([exact] if tails else []);data['sourceBlobs']={x.name:blob(x) for x in sources};return data
if __name__=='__main__':print(json.dumps(summary(Path(sys.argv[1])),indent=2))
