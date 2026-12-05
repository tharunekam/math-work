"""Replay the six explicit equivalences between projective short directions."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from struct import unpack_from
import json

def add(x,y):return (x+y)%3+3*add(x//3,y//3) if x or y else 0
def test(ok,desc):
    if not ok:raise ValueError(desc)
def main():
    p=ArgumentParser(description=__doc__);p.add_argument('work',type=Path)
    a=p.parse_args();w=a.work;here=Path(__file__).resolve().parent
    data=json.loads((here/'affine-third-short-equivalences.json').read_bytes());n=2187
    arrays={}
    for stage,filename,expected in [('bare','labels.bin',data['base_class_sha256']),('1996','conditional-groups.bin',data['model_1996_class_sha256'])]:
        raw=(w/filename).read_bytes();test(len(raw)==3481*n*4 and sha256(raw).hexdigest()==expected,'class labels');arrays[stage]=raw
    prior=(w/'flags.bin').read_bytes();test(sha256(prior).hexdigest()=='02a140bb3bed664947680fb5cdf201cfe847406cb47db7574140de55e5dbeede','bare positives')
    cond=(w/'model-1996-feedback-flags.bin').read_bytes();test(sha256(cond).hexdigest()=='e7360e5193ddbe5ec015d97fa034a0b61933ec12e8e014586301b4abb676f35f','conditional positives')
    def label(stage,f,p):return unpack_from('<I',arrays[stage],4*(n*f+p))[0]
    for stage,first,second,proof in data['pairs']:
        test(len(proof)==2 and first!=second, 'two distinct signed axes')
        for axis,(f,x,y,z,d,c) in zip((first,second),proof):
            test(len({x,y,z})==3 and add(x,add(y,z))==0 and axis==d,'affine progression')
            test(min(add(x,add(y,y)),add(y,add(x,x)))==d,'projective direction')
            test(all(prior[label('bare',f,p)]==1 if stage=='bare' else cond[n*f+p]==1 for p in (x,y)),'required fragment points')
            test(label(stage,f,z)==c==proof[0][-1],'identical physical membership indicator')
    print(json.dumps({'replayed_unconditional_pairs':sum(r[0]=='bare' for r in data['pairs']),'replayed_conditional_pairs':sum(r[0]=='1996' for r in data['pairs'])}))
if __name__=='__main__':main()
