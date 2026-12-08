"""Check every mixed observer phase-pair binding and its residual exact witness."""
import hashlib,json,sys
from pathlib import Path

def load(f):return json.loads(f.read_text())
def git_hash(path):
    b=path.read_bytes();return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\x00'+b).hexdigest()

def summarize(root):
    p=root/'native-physical/supports.json';q=root/'reverse/supports.json';P=load(p);Q=load(q);t=root/'torsion-traces.json';files=sorted((root/'pair-grades').glob('rows-*.json'))
    assert not P['wildRecords'] and not Q['wildRecords']
    assert P['rawRecords']==Q['rawRecords']==192
    logs=[r for f in files for r in load(f)];assert [x['k'] for x in logs]==list(range(len(P['supports'])))
    qmass={}
    for r in Q['supports']:
        for i in r['recordIds']:qmass[i]=qmass.get(i,0)+len(r['realRoots'])
    residual=[];totals={k:0 for k in ['total','torsion','collision','rejected','physical']};upper=0
    for r,s in zip(logs,P['supports']):
        assert r['total']==2*len(s['realRoots'])*sum(qmass.get(i,0) for i in s['recordIds'])
        assert r['total']==sum(r[k] for k in ['torsion','collision','rejected','physical'])+len(r['residual'])
        for k in totals:totals[k]+=r[k]
        upper=max(upper,r['upper']);residual.extend([r['k'],*t] for t in r['residual'])
    assert upper<12
    e=root/'pair-grades/exact-pairs.json';f=root/'pair-grades/exact-radial.json';pairs=load(e);radial=load(f);assert [z['binding'] for z in pairs]==residual
    second=[]
    for z in pairs:
        assert z['pieces']
        for piece in z['pieces']:
            if piece['witness'][0]=='survives':second.append(z['binding'])
            else:assert piece['witness'][0] in ['zero guard','nonzero seed','unsatisfied label group']
    assert [z['binding'] for z in radial]==second and all(not z['fifthLabels'] for z in radial)
    return {'geometricAssignments':96,'algebraicRecords':192,'firstRealTraceSupports':len(P['supports']),'secondRealTraceSupports':len(Q['supports']),'pairCounts':totals,'initialResidual':len(residual),'radialResidual':len(second),'finalResidual':0,'maximumExtras':upper,'sourceBlobs':{str(x.relative_to(root)):git_hash(x) for x in [p,q,t,*files,e,f]}}
if __name__=='__main__':print(json.dumps(summarize(Path(sys.argv[1])),indent=2))
