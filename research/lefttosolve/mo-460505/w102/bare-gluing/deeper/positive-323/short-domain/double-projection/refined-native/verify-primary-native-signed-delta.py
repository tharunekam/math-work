"""Cross-check the conditional 24,134-orbit signed mask by enumerating projective lines."""
import argparse
import base64
import hashlib
import json
from pathlib import Path
import zlib

HERE=Path(__file__).resolve().parent
SHORT=HERE.parent.parent
N=2187
def read(p):return json.loads(p.read_bytes())
def sha(data):return hashlib.sha256(data).hexdigest()
def add(a,b):
    out=0
    for z in (1,3,9,27,81,243,729):out+=z*((a//z+b//z)%3)
    return out
neg=[add(a,a) for a in range(N)]
rep=[min(a,neg[a]) for a in range(N)]
dirs=[a for a in range(1,N) if rep[a]==a]
def line(a,b):
    return tuple(sorted((a,b,rep[add(a,b)],rep[add(a,neg[b])])))
def bit(data,d,t):
    i=N*d+t
    return (data[i>>3]>>(i&7))&1
def mark(data,d,t):
    i=N*d+t
    data[i>>3]|=1<<(i&7)
def unpack(obj):return bytearray(zlib.decompress(base64.b64decode(obj['bitmask_zlib_base64'],validate=True)))
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--latest-absolute',type=Path)
    args=p.parse_args()
    record=read(HERE/'primary-three-native-supports-signed-delta.json')
    previous=unpack(read(SHORT/'signed1834-cumulative-exclusions.json'))
    for path,field in [(HERE.parent/'local-checkpoints/cumulative-000-047.json','new_signed_cells_above_143056'),
                       (HERE.parent/'unique-secondary-native/cumulative.json','fresh_cells'),
                       (HERE/'lower-000-047-complete.json','fresh_conditional_signed_cells'),
                       (HERE/'three-selected-1861-receipt.json','new_signed_cells')]:
        for d,t in read(path)[field]:
            if bit(previous,d,t):raise ValueError('duplicate old bit')
            mark(previous,d,t)
    assert sha(previous)==record['prior_conditional_raw_sha']
    absolute=unpack(read(SHORT/'absolute-signed-623903.json'))
    assert sha(absolute)==record['comparison_absolute_sha']
    findings=set()
    for d,s in [(17,742),(33,393),(35,112)]:
        live=set()
        for k in [1857,1861]:
            data=read(HERE/f'primary-{k}-native-{d}.json')['family']
            assert (data['axis'],data['total'])==(d,s)
            for h in data['cases']:
                if h['witness'] is None:
                    live.update(tuple(c) for c in h['cells'])
        U=line(d,rep[s])
        pencils={line(u,x) for u in U for x in dirs if x!=u}
        assert len(pencils)==1453
        for L in pencils:
            for hole in L:
                arms=[a for a in L if a!=hole]
                for t in (hole,neg[hole]):
                    admitted=[(a,t) in live for a in arms]
                    assert len(set(admitted))==1
                    if any(admitted):continue
                    prior=[bool(bit(previous,a,t) or bit(absolute,a,t)) for a in arms]
                    assert len(set(prior))==1
                    if not prior[0]:findings.add((min(arms),t))
    packed=base64.b64decode(record['ordered_orbits_base64'],validate=True)
    assert sha(packed)==record['packing_sha256']
    expected=[(a*16+(b>>4),(b&15)*256+c) for a,b,c in zip(packed[::3],packed[1::3],packed[2::3])]
    assert sorted(findings)==expected and len(findings)==24134
    delta=bytearray(len(previous))
    for a,t in sorted(findings):
        for d in {a,rep[add(a,t)],rep[add(a,neg[t])]}:
            assert not bit(delta,d,t)
            mark(delta,d,t);mark(previous,d,t)
    assert sha(delta)==record['delta_sha'] and sha(previous)==record['cumulative_conditional_sha']
    if args.latest_absolute:
        current=unpack(read(args.latest_absolute))
        assert sha(current)==record['latest_absolute_sha']
        overlap=sum((x&y).bit_count() for x,y in zip(current,delta))
        assert overlap==record['latest_new_delta_overlap_cells']
    print(json.dumps({'verified_orbits':len(findings),'new_signed_cells':3*len(findings),'conditional_increment':sum(v.bit_count() for v in previous),'raw_sha':sha(previous)}))
if __name__=='__main__':main()
